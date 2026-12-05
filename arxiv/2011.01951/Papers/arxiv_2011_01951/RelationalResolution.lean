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

public import Papers.arxiv_2011_01951.RelationalTrace
public import Papers.arxiv_2011_01951.ParadoxStates

/-!
# Relational Resolution of the Paradox of the Third Particle

Formalizes Subsection 4.4 ("Relational resolution of the paradox", `qrf.tex:1250-1273`) of
`arXiv:2011.01951` (*Quantum* 5, 530 (2021)) under standard Lean axioms:

1. General $(N+M)$-particle product-state projection and relational-trace composition over
   symmetry and observational equivalence classes (`qrf.tex:1253-1258`).
2. Explicit formulas for $\hat\Pi_{\mathrm{phys}}^{(3)}(|\Psi\rangle\langle\Psi|)$,
   $|\Psi\rangle\langle\Psi| = |\psi\rangle\langle\psi| \otimes |c\rangle\langle c|$, and
   $\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|) = \mathrm{Trel}_3(|\Psi'\rangle\langle\Psi'|) =
   \frac{1}{n}\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$ (`qrf.tex:1261-1270`).
3. Omitted scalar factor $1/n$ in `qrf.tex:1268` (present in `qrf.tex:1267` and
   `qrf.tex:1269-1270`, together with its sharp repair and a non-vacuous counterexample.
4. Conditional-state recovery (`condRelState`, `qrf.tex:1272`) of
   $\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$ and unambiguous preservation of the
   relative phase $\theta$ whenever $2(a + b) \neq 0$ in $\mathbb{Z}_n$.

## Main declarations

* `Papers.arxiv_2011_01951.physSuperop_eq_of_obsEquiv`,
  `Papers.arxiv_2011_01951.prodPhysProj_conj_physSuperop_tensorMat`,
  `Papers.arxiv_2011_01951.relTrace_physSuperop_tensorMat`: product-state relational trace laws.
* `Papers.arxiv_2011_01951.physSuperop_ketBra_paradoxPsi3`,
  `Papers.arxiv_2011_01951.ketBra_paradoxPsi3_eq_tensorMat`,
  `Papers.arxiv_2011_01951.relTrace_ketBra_paradoxPsi3`,
  `Papers.arxiv_2011_01951.relTrace_ketBra_paradoxPsi3Aligned`: relational trace on $|\Psi\rangle$
  and $|\Psi'\rangle$.
* `Papers.arxiv_2011_01951.relTrace_ketBra_paradoxPsi3_missing_inv_n_counterexample`,
  `Papers.arxiv_2011_01951.relTrace_ketBra_paradoxPsi3_missing_inv_n_witness`: counterexamples
  to `qrf.tex:1268`.
* `Papers.arxiv_2011_01951.trace_ketBra_paradoxPsi3_mul_physProj`,
  `Papers.arxiv_2011_01951.condRelState_ketBra_paradoxPsi3`,
  `Papers.arxiv_2011_01951.relTrace_ketBra_paradoxPsi3_phase_preserved`: conditional relational
  state recovery and phase preservation.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:1250-1273`): Subsection 4.4 ("Relational
  resolution of the
  paradox").

## Formalization notes

* In `qrf.tex:1268`, the middle equality
  $\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|) = \Pi_{\mathrm{phys}}^{(2)} |\psi\rangle\langle\psi|
  \Pi_{\mathrm{phys}}^{(2)}$ omits the factor $1/n = \langle c | \Pi_{\mathrm{phys}}^{(1)} | c
  \rangle$ present in `qrf.tex:1267` and `qrf.tex:1269-1270` (where coefficients are $1/(2n^2)$).
  For every $n \ge 2$ with $2(a+b) \neq 0$ (or $e^{i\theta} \neq -1$),
  $\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|) = \frac{1}{n}
  \hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|) \neq
  \hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

private local instance instNeZeroAddLeftRes {n : ℕ} (m : ℕ) [NeZero n] : NeZero (n + m) :=
  ⟨by have := NeZero.ne n; omega⟩

/-! ### Private helpers -/

private lemma fin2_cases_res : ∀ i : Fin 2, i = 0 ∨ i = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma fin3_cases_res : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma neg_eq_self_iff_two_mul_res {n : ℕ} (x : ZMod n) : -x = x ↔ 2 * x = 0 :=
  ⟨fun h ↦ by calc 2 * x = x + x := two_mul x
    _ = -x + x := by nth_rw 1 [← h]
    _ = 0 := neg_add_cancel x,
   fun h ↦ neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using h)⟩

private lemma paradoxRel2_ne_iff_res (n : ℕ) (a b : ZMod n) :
    (fun _ : Fin 1 ↦ Multiplicative.ofAdd (a + b)) ≠
      (fun _ : Fin 1 ↦ Multiplicative.ofAdd (-(a + b))) ↔ 2 * (a + b) ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_one]
  simp only [Equiv.apply_eq_iff_eq]
  rw [eq_comm, neg_eq_self_iff_two_mul_res (a + b)]

private lemma paradoxRel3_ne_iff_two_mul {n : ℕ} (a b c : ZMod n) :
    (![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)] :
        Fin 2 → Multiplicative (ZMod n)) ≠
      ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)] ↔
      2 * a ≠ 0 ∨ 2 * b ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.apply_eq_iff_eq, not_and]
  have h1 : (a + b = -(a + b)) ↔ 2 * (a + b) = 0 := by
    rw [eq_comm, neg_eq_self_iff_two_mul_res]
  have h2 : (a + c = -a + c) ↔ 2 * a = 0 := by
    rw [← neg_eq_self_iff_two_mul_res a, eq_comm]; exact add_left_inj c
  rw [h1, h2]
  exact ⟨fun h ↦ by
      by_contra hnot; push Not at hnot
      exact h (by rw [mul_add, hnot.1, hnot.2, add_zero]) hnot.1,
    fun h hsum ha ↦ h.elim (fun h0 ↦ h0 ha) fun h0 ↦ h0 (by
      calc 2 * b = 2 * (a + b) - 2 * a := by ring
        _ = 0 := by rw [hsum, ha, sub_zero])⟩

private lemma configOfRel_fin2_res (n : ℕ) (g h : ZMod n) :
    configOfRel (N := 2) (Multiplicative.ofAdd g) (fun _ : Fin 1 ↦ Multiplicative.ofAdd h) =
      ![Multiplicative.ofAdd g, Multiplicative.ofAdd (h + g)] := by
  refine funext fun i ↦ ?_; rcases fin2_cases_res i with rfl | rfl
  · simp
  · rw [show (1 : Fin 2) = ⟨(0 : Fin 1).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ, ← ofAdd_add]; rfl

private lemma configOfRel_fin3_res (n : ℕ) (g h₁ h₂ : ZMod n) :
    configOfRel (N := 3) (Multiplicative.ofAdd g)
        ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] =
      ![Multiplicative.ofAdd g, Multiplicative.ofAdd (h₁ + g), Multiplicative.ofAdd (h₂ + g)] := by
  refine funext fun i ↦ ?_; rcases fin3_cases_res i with rfl | rfl | rfl
  · simp
  · rw [show (1 : Fin 3) = ⟨(0 : Fin 2).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ]; simp [← ofAdd_add]
  · rw [show (2 : Fin 3) = ⟨(1 : Fin 2).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ]; simp [← ofAdd_add]

private lemma paradoxPsi2_eq_configOfRel (n : ℕ) (a b : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    let h : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    paradoxPsi2 n a b θ = ((Real.sqrt 2 : ℂ)⁻¹) •
      (configKet (configOfRel (Multiplicative.ofAdd (-a)) h) +
        Complex.exp ((θ : ℂ) * Complex.I) •
          configKet (configOfRel (Multiplicative.ofAdd a) j)) := by
  intro G h j
  have h1 : configOfRel (N := 2) (Multiplicative.ofAdd (-a)) h =
      ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b] := by
    rw [configOfRel_fin2_res]; refine funext fun i ↦ ?_
    rcases fin2_cases_res i with rfl | rfl <;> simp [add_neg_cancel_comm]
  have h2 : configOfRel (N := 2) (Multiplicative.ofAdd a) j =
      ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)] := by
    rw [configOfRel_fin2_res]; refine funext fun i ↦ ?_
    rcases fin2_cases_res i with rfl | rfl <;> simp
  rw [paradoxPsi2_def, h1, h2]

private lemma paradoxPsi3_eq_configOfRel (n : ℕ) (a b c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    let l : Fin (3 - 1) → G := ![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)]
    let p : Fin (3 - 1) → G := ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)]
    paradoxPsi3 n a b c θ = ((Real.sqrt 2 : ℂ)⁻¹) •
      (configKet (configOfRel (Multiplicative.ofAdd (-a)) l) +
        Complex.exp ((θ : ℂ) * Complex.I) •
          configKet (configOfRel (Multiplicative.ofAdd a) p)) := by
  intro G l p
  have h1 : configOfRel (N := 3) (Multiplicative.ofAdd (-a)) l =
      ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b, Multiplicative.ofAdd c] := by
    rw [configOfRel_fin3_res]; refine funext fun i ↦ ?_
    rcases fin3_cases_res i with rfl | rfl | rfl <;> simp [add_neg_cancel_comm]
  have h2 : configOfRel (N := 3) (Multiplicative.ofAdd a) p =
      ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b), Multiplicative.ofAdd c] := by
    rw [configOfRel_fin3_res]; refine funext fun i ↦ ?_
    rcases fin3_cases_res i with rfl | rfl | rfl <;> simp
  rw [paradoxPsi3_def, h1, h2]

private lemma paradoxPsi3Aligned_eq_configOfRel (n : ℕ) (a b c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    let l : Fin (3 - 1) → G := ![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)]
    let p : Fin (3 - 1) → G := ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)]
    paradoxPsi3Aligned n a b c θ = ((Real.sqrt 2 : ℂ)⁻¹) •
      (configKet (configOfRel (1 : G) l) +
        Complex.exp ((θ : ℂ) * Complex.I) • configKet (configOfRel (1 : G) p)) := by
  intro G l p
  have h1 : configOfRel (N := 3) (1 : G) l =
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)] := by
    rw [show (1 : G) = Multiplicative.ofAdd 0 from rfl, configOfRel_fin3_res]; simp
  have h2 : configOfRel (N := 3) (1 : G) p =
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b)),
        Multiplicative.ofAdd (-a + c)] := by
    rw [show (1 : G) = Multiplicative.ofAdd 0 from rfl, configOfRel_fin3_res]; simp
  rw [paradoxPsi3Aligned_def, h1, h2]

private lemma ketBra_unit_pair_res {ι : Type*} (s e : ℂ) (u v : EuclideanSpace ℂ ι) :
    ketBra (s • (u + e • v)) (s • (u + e • v)) =
      (s * star s) • (ketBra u u + star e • ketBra u v + e • ketBra v u +
        (e * star e) • ketBra v v) := by
  simp only [ketBra_smul_left, ketBra_smul_right, ketBra_add_left, ketBra_add_right,
    smul_smul, smul_add, star_mul']
  rw [show star s * s = s * star s by ring, show star s * (s * e) = (s * star s) * e by ring,
    show star s * star e * s = (s * star s) * star e by ring,
    show star s * star e * (s * e) = (s * star s) * (e * star e) by ring]
  abel

private lemma physSuperop_ketBra_two_sector {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (g₁ g₂ : G) (h₁ h₂ : Fin (N - 1) → G) (θ : ℝ) :
    let ψ : SystemSpace G N := ((Real.sqrt 2 : ℂ)⁻¹) •
      (configKet (configOfRel g₁ h₁) +
        Complex.exp ((θ : ℂ) * Complex.I) • configKet (configOfRel g₂ h₂))
    physSuperop G N (ketBra ψ ψ) =
      ((2 * (Fintype.card G : ℂ))⁻¹) • ketBra (charState h₁ 1) (charState h₁ 1) +
      (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (Fintype.card G : ℂ))) •
        ketBra (charState h₁ 1) (charState h₂ 1) +
      (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (Fintype.card G : ℂ))) •
        ketBra (charState h₂ 1) (charState h₁ 1) +
      ((2 * (Fintype.card G : ℂ))⁻¹) • ketBra (charState h₂ 1) (charState h₂ 1) := by
  intro ψ
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (Fintype.card G) : ℂ)⁻¹
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hproj : Matrix.toEuclideanLin (physProj G N) ψ =
      s • (charState h₁ 1 + e • charState h₂ 1) := by
    simp only [ψ, s, e, map_smul, map_add, ← physAvgGlobal_eq_physProj,
      toEuclideanLin_physAvgGlobal_configOfRel, smul_add, smul_smul]
    congr 2; ring_nf
  have hss : s * star s = (2 * (Fintype.card G : ℂ))⁻¹ := by
    have hr : star s = s := by simp [s]
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hG : (Real.sqrt (Fintype.card G) : ℂ) * (Real.sqrt (Fintype.card G) : ℂ) =
        (Fintype.card G : ℂ) := by norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [hr]
    calc s * s = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
          ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ * (Real.sqrt (Fintype.card G) : ℂ)⁻¹) := by
          simp only [s]; ring
      _ = (2 : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ := by rw [← mul_inv, ← mul_inv, h2, hG]
      _ = (2 * (Fintype.card G : ℂ))⁻¹ := by rw [mul_inv, mul_comm]
  have hee : e * star e = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    have hz : (θ : ℂ) * Complex.I + (θ : ℂ) * -Complex.I = 0 := by ring
    rw [hz, Complex.exp_zero]
  have hse : star e = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [physSuperop_eq_physProj_conj, mul_ketBra, ketBra_mul, physProj_conjTranspose, hproj,
    ketBra_unit_pair_res, hss, hee, one_smul, hse]
  dsimp only [e]
  simp only [smul_add, smul_smul, div_eq_mul_inv, mul_comm]

private lemma trace_physSuperop_ketBra_two_sector {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (g₁ g₂ : G) {h₁ h₂ : Fin (N - 1) → G} (hne : h₁ ≠ h₂)
    (θ : ℝ) :
    let ψ : SystemSpace G N := ((Real.sqrt 2 : ℂ)⁻¹) •
      (configKet (configOfRel g₁ h₁) +
        Complex.exp ((θ : ℂ) * Complex.I) • configKet (configOfRel g₂ h₂))
    (physSuperop G N (ketBra ψ ψ)).trace = (Fintype.card G : ℂ)⁻¹ := by
  intro ψ
  rw [physSuperop_ketBra_two_sector g₁ g₂ h₁ h₂ θ]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_ketBra, inner_charState_self,
    mul_one]
  rw [inner_charState_of_ne (Or.inl hne.symm), inner_charState_of_ne (Or.inl hne)]
  simp only [mul_zero, add_zero]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; ring

private lemma trace_physSuperop_mul_res {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] (X Y : SystemMat G K) :
    (physSuperop G K X * Y).trace = (X * physSuperop G K Y).trace := by
  rw [physSuperop_eq_physProj_conj, physSuperop_eq_physProj_conj, mul_assoc (physProj G K * X),
    Matrix.trace_mul_comm, ← mul_assoc (physProj G K * Y), Matrix.trace_mul_comm _ X]

private lemma trace_mul_physProj_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] (ρ : SystemMat G K) :
    (ρ * physProj G K).trace = (physSuperop G K ρ).trace := by
  rw [physSuperop_eq_physProj_conj, Matrix.trace_mul_comm (physProj G K * ρ),
    ← mul_assoc (physProj G K), physProj_mul_physProj, Matrix.trace_mul_comm]

private lemma configKet_fin3_eq_mul {G : Type*} (x₀ x₁ x₂ : G) (x : Fin 3 → G) :
    configKet ![x₀, x₁, x₂] x =
      configKet ![x₀, x₁] (splitConfigEquiv G 2 1 x).1 *
        configKet (fun _ : Fin 1 ↦ x₂) (splitConfigEquiv G 2 1 x).2 := by
  classical
  have hs : splitConfigEquiv G 2 1 ![x₀, x₁, x₂] = (![x₀, x₁], fun _ : Fin 1 ↦ x₂) := by
    rw [splitConfigEquiv_apply]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · rcases fin2_cases_res i with rfl | rfl <;> rfl
    · have hj : j = 0 := Fin.ext (by omega); subst hj; rfl
  have hiff : x = ![x₀, x₁, x₂] ↔
      (splitConfigEquiv G 2 1 x).1 = ![x₀, x₁] ∧
      (splitConfigEquiv G 2 1 x).2 = fun _ : Fin 1 ↦ x₂ := by
    rw [← (splitConfigEquiv G 2 1).apply_eq_iff_eq, hs, Prod.ext_iff]
  by_cases h1 : (splitConfigEquiv G 2 1 x).1 = ![x₀, x₁] <;>
    by_cases h2 : (splitConfigEquiv G 2 1 x).2 = fun _ : Fin 1 ↦ x₂
  · rw [configKet_apply, configKet_apply, configKet_apply,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr ⟨h1, h2⟩) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), one_mul]
  · rw [configKet_apply, configKet_apply, configKet_apply,
      ite_eq_right_iff.mpr (fun hn ↦ absurd (hiff.mp hn).2 h2),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn h2), mul_zero]
  · rw [configKet_apply, configKet_apply, configKet_apply,
      ite_eq_right_iff.mpr (fun hn ↦ absurd (hiff.mp hn).1 h1),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn h1), zero_mul]
  · rw [configKet_apply, configKet_apply, configKet_apply,
      ite_eq_right_iff.mpr (fun hn ↦ absurd (hiff.mp hn).1 h1),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn h1), zero_mul]

/-! ### Part 1: General $(N+M)$-particle product composition (`qrf.tex:1253-1258`) -/

/-- The physical superoperator $\hat\Pi_{\mathrm{phys}}$ respects observational equivalence. -/
theorem physSuperop_eq_of_obsEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] {ρ σ : SystemMat G K} (hobs : ObsEquiv ρ σ) :
    physSuperop G K ρ = physSuperop G K σ := by
  rw [obsEquiv_iff_forall_invSubalgebra] at hobs
  refine eq_of_forall_hsInner_left fun A ↦ ?_
  rw [hsInner_def, hsInner_def, ← trace_physSuperop_mul_res, ← trace_physSuperop_mul_res]
  exact hobs _ (physSubalgebra_le_invSubalgebra (physSuperop_mem_physSubalgebra Aᴴ))

/-- The physical superoperator $\hat\Pi_{\mathrm{phys}}$ respects symmetry equivalence. -/
theorem physSuperop_eq_of_symEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] {ρ σ : SystemMat G K} (hsym : SymEquiv ρ σ) :
    physSuperop G K ρ = physSuperop G K σ :=
  physSuperop_eq_of_obsEquiv hsym.obsEquiv

/-- Composing $\hat\Pi_{\mathrm{phys}}$ after $\Pi_{\mathrm{inv}}$ equals
$\hat\Pi_{\mathrm{phys}}$. -/
theorem physSuperop_invTwirlSym (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (K : ℕ) [NeZero K] (ρ : SystemMat G K) :
    physSuperop G K (invTwirlSym G K ρ) = physSuperop G K ρ :=
  physSuperop_eq_of_obsEquiv (obsEquiv_iff_invTwirlSym_eq.mpr (invTwirlSym_idem ρ))

/-- Product-state projection identity (`qrf.tex:1254-1256`) for any state observationally
equivalent to $\rho^{(N)} \otimes \rho^{(M)}$. -/
theorem prodPhysProj_conj_physSuperop_tensorMat_of_obsEquiv {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N M : ℕ} [NeZero N] [NeZero M] (ρN : SystemMat G N) (ρM : SystemMat G M)
    {ρ' : SystemMat G (N + M)} (hobs : ObsEquiv ρ' (tensorMat ρN ρM)) :
    tensorMat (physProj G N) (physProj G M) * physSuperop G (N + M) ρ' *
        tensorMat (physProj G N) (physProj G M) =
      tensorMat (physSuperop G N ρN) (physSuperop G M ρM) := by
  let P := tensorMat (physProj G N) (physProj G M)
  let Q := physProj G (N + M)
  have hPQ : P * Q = P := by
    simp only [P, Q, ← physProj_tensor_one_mul_physProj, mul_assoc, physProj_mul_physProj]
  have hQP : Q * P = P := by
    simp only [P, Q, ← physProj_mul_tensor_one_physProj, ← mul_assoc, physProj_mul_physProj]
  rw [physSuperop_eq_of_obsEquiv hobs, physSuperop_eq_physProj_conj]
  change P * (Q * tensorMat ρN ρM * Q) * P = _
  rw [← mul_assoc P, ← mul_assoc P, hPQ, mul_assoc (P * tensorMat ρN ρM) Q P, hQP]
  rw [tensorMat_mul_tensorMat, tensorMat_mul_tensorMat, ← physSuperop_eq_physProj_conj,
    ← physSuperop_eq_physProj_conj]

/-- Product-state projection identity (`qrf.tex:1254-1256`) for any state symmetry-equivalent
to $\rho^{(N)} \otimes \rho^{(M)}$. -/
theorem prodPhysProj_conj_physSuperop_tensorMat {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N M : ℕ} [NeZero N] [NeZero M] (ρN : SystemMat G N) (ρM : SystemMat G M)
    {ρ' : SystemMat G (N + M)} (hsym : SymEquiv ρ' (tensorMat ρN ρM)) :
    tensorMat (physProj G N) (physProj G M) * physSuperop G (N + M) ρ' *
        tensorMat (physProj G N) (physProj G M) =
      tensorMat (physSuperop G N ρN) (physSuperop G M ρM) :=
  prodPhysProj_conj_physSuperop_tensorMat_of_obsEquiv ρN ρM hsym.obsEquiv

/-- Relational trace of $\hat\Pi_{\mathrm{phys}}^{(N+M)}(\tilde\rho)$ and $\tilde\rho$ for any
state observationally equivalent to $\rho^{(N)} \otimes \rho^{(M)}$ (`qrf.tex:1258`). -/
theorem relTrace_physSuperop_tensorMat_of_obsEquiv {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N M : ℕ} [NeZero N] [NeZero M] (ρN : SystemMat G N) (ρM : SystemMat G M)
    {ρ' : SystemMat G (N + M)} (hobs : ObsEquiv ρ' (tensorMat ρN ρM)) :
    relTrace G N M (physSuperop G (N + M) ρ') =
      (physSuperop G M ρM).trace • physSuperop G N ρN ∧
    relTrace G N M ρ' = (physSuperop G M ρM).trace • physSuperop G N ρN := by
  have h1 : relTrace G N M (physSuperop G (N + M) ρ') =
      (physSuperop G M ρM).trace • physSuperop G N ρN := by
    rw [relTrace_eq_partialTraceLast,
      prodPhysProj_conj_physSuperop_tensorMat_of_obsEquiv ρN ρM hobs, partialTraceLast_tensorMat]
  have hcomp : relTrace G N M (physSuperop G (N + M) ρ') = relTrace G N M ρ' :=
    congrArg (fun L : SystemMat G (N + M) →ₗ[ℂ] SystemMat G N ↦ L ρ')
      (relTrace_comp_physSuperop G N M)
  exact ⟨h1, hcomp.symm.trans h1⟩

/-- Relational trace of $\hat\Pi_{\mathrm{phys}}^{(N+M)}(\tilde\rho)$ and $\tilde\rho$ for any
state symmetry-equivalent to $\rho^{(N)} \otimes \rho^{(M)}$ (`qrf.tex:1258`). -/
theorem relTrace_physSuperop_tensorMat {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] (ρN : SystemMat G N) (ρM : SystemMat G M)
    {ρ' : SystemMat G (N + M)} (hsym : SymEquiv ρ' (tensorMat ρN ρM)) :
    relTrace G N M (physSuperop G (N + M) ρ') =
      (physSuperop G M ρM).trace • physSuperop G N ρN ∧
    relTrace G N M ρ' = (physSuperop G M ρM).trace • physSuperop G N ρN :=
  relTrace_physSuperop_tensorMat_of_obsEquiv ρN ρM hsym.obsEquiv

/-- Relational trace of a product operator $\rho^{(N)} \otimes \rho^{(M)}$ (`qrf.tex:1258`). -/
theorem relTrace_tensorMat {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] (ρN : SystemMat G N) (ρM : SystemMat G M) :
    relTrace G N M (tensorMat ρN ρM) = (physSuperop G M ρM).trace • physSuperop G N ρN :=
  (relTrace_physSuperop_tensorMat_of_obsEquiv ρN ρM (obsEquiv_iff_invTwirlSym_eq.mpr rfl)).2

/-! ### Part 2: Application to `paradoxPsi3` & `paradoxPsi3Aligned` (`qrf.tex:1261-1272`) -/

/-- Explicit physical projection $\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$ of
the two-particle paradox state. -/
theorem physSuperop_ketBra_paradoxPsi2 (n : ℕ) [NeZero n] (a b : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    let h : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    physSuperop G 2 (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)) =
      ((2 * (n : ℂ))⁻¹) • ketBra (charState h 1) (charState h 1) +
      (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ))) •
        ketBra (charState h 1) (charState j 1) +
      (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ))) •
        ketBra (charState j 1) (charState h 1) +
      ((2 * (n : ℂ))⁻¹) • ketBra (charState j 1) (charState j 1) := by
  intro G h j
  rw [paradoxPsi2_eq_configOfRel, physSuperop_ketBra_two_sector, Fintype.card_multiplicative,
    ZMod.card]

/-- Explicit physical projection $\hat\Pi_{\mathrm{phys}}^{(3)}(|\Psi\rangle\langle\Psi|)$ of
the three-particle paradox state (`qrf.tex:1262-1263`). -/
theorem physSuperop_ketBra_paradoxPsi3 (n : ℕ) [NeZero n] (a b c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    let l : Fin (3 - 1) → G := ![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)]
    let p : Fin (3 - 1) → G := ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)]
    physSuperop G 3 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      ((2 * (n : ℂ))⁻¹) • ketBra (charState l 1) (charState l 1) +
      (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ))) •
        ketBra (charState l 1) (charState p 1) +
      (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ))) •
        ketBra (charState p 1) (charState l 1) +
      ((2 * (n : ℂ))⁻¹) • ketBra (charState p 1) (charState p 1) := by
  intro G l p
  rw [paradoxPsi3_eq_configOfRel, physSuperop_ketBra_two_sector, Fintype.card_multiplicative,
    ZMod.card]

/-- The aligned three-particle state $|\Psi'\rangle$ has the same physical projection as
$|\Psi\rangle$. -/
theorem physSuperop_ketBra_paradoxPsi3Aligned (n : ℕ) [NeZero n] (a b c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    physSuperop G 3 (ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ)) =
      physSuperop G 3 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) := by
  intro G
  rw [paradoxPsi3Aligned_eq_configOfRel, physSuperop_ketBra_two_sector,
    Fintype.card_multiplicative, ZMod.card, physSuperop_ketBra_paradoxPsi3]

/-- Product-operator decomposition $|\Psi\rangle\langle\Psi| = |\psi\rangle\langle\psi| \otimes
|c\rangle\langle c|$ of the three-particle paradox state. -/
theorem ketBra_paradoxPsi3_eq_tensorMat (n : ℕ) (a b c : ZMod n) (θ : ℝ) :
    ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ) =
      tensorMat (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ))
        (ketBra (configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd c))
          (configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd c))) := by
  let G := Multiplicative (ZMod n)
  let cKet : SystemSpace G 1 := configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd c)
  have hval (x : Fin 3 → G) : paradoxPsi3 n a b c θ x =
      paradoxPsi2 n a b θ (splitConfigEquiv G 2 1 x).1 *
        cKet (splitConfigEquiv G 2 1 x).2 := by
    simp only [paradoxPsi3_def, paradoxPsi2_def, cKet, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, configKet_fin3_eq_mul]
    ring
  ext x y; simp only [ketBra_apply, tensorMat_apply, hval x, hval y, star_mul']; ring

private theorem trace_physSuperop_ketBra_configKet_fin1 (n : ℕ) [NeZero n] (c : ZMod n) :
    (physSuperop (Multiplicative (ZMod n)) 1
      (ketBra (configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd c))
        (configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd c)))).trace = (n : ℂ)⁻¹ := by
  let G := Multiplicative (ZMod n)
  let h₀ : Fin (1 - 1) → G := fun _ ↦ 1
  have hc : (fun _ : Fin 1 ↦ Multiplicative.ofAdd c) = configOfRel (Multiplicative.ofAdd c) h₀ :=
    funext fun i ↦ by
      have hi : i = 0 := Fin.ext (by omega)
      subst hi; simp [configOfRel_apply, relCoord_zero]
  have hproj : Matrix.toEuclideanLin (physProj G 1)
      (configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd c)) =
      ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • charState h₀ 1 := by
    rw [hc, ← physAvgGlobal_eq_physProj, toEuclideanLin_physAvgGlobal_configOfRel,
      Fintype.card_multiplicative, ZMod.card]
  have hsq : ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    have hr : star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (Real.sqrt (n : ℝ) : ℂ)⁻¹ := by simp
    rw [hr, ← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [physSuperop_eq_physProj_conj, mul_ketBra, ketBra_mul, physProj_conjTranspose, hproj,
    ketBra_smul_left, ketBra_smul_right, smul_smul, hsq, Matrix.trace_smul, trace_ketBra,
    inner_charState_self, smul_eq_mul, mul_one]

/-- Relational trace of $|\Psi\rangle\langle\Psi|$ equals
$\frac{1}{n}\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$. -/
theorem relTrace_ketBra_paradoxPsi3 (n : ℕ) [NeZero n] (a b c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      ((n : ℂ)⁻¹) • physSuperop G 2 (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)) := by
  intro G
  rw [ketBra_paradoxPsi3_eq_tensorMat, relTrace_tensorMat,
    trace_physSuperop_ketBra_configKet_fin1]

/-- Explicit $1/(2n^2)$ formula for $\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|)$
(`qrf.tex:1269-1270`). -/
theorem relTrace_ketBra_paradoxPsi3_eq_decomp (n : ℕ) [NeZero n] (a b c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    let h : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      ((2 * (n : ℂ) ^ 2)⁻¹) • ketBra (charState h 1) (charState h 1) +
      (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ) ^ 2)) •
        ketBra (charState h 1) (charState j 1) +
      (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ) ^ 2)) •
        ketBra (charState j 1) (charState h 1) +
      ((2 * (n : ℂ) ^ 2)⁻¹) • ketBra (charState j 1) (charState j 1) := by
  intro G h j
  have h1 : (n : ℂ)⁻¹ * (2 * (n : ℂ))⁻¹ = (2 * (n : ℂ) ^ 2)⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  have h2 (z : ℂ) : (n : ℂ)⁻¹ * (z / (2 * (n : ℂ))) = z / (2 * (n : ℂ) ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, h1]
  rw [relTrace_ketBra_paradoxPsi3, physSuperop_ketBra_paradoxPsi2]
  dsimp only [h, j]; simp only [smul_add, smul_smul, h1, h2]

/-- The aligned three-particle state $|\Psi'\rangle$ yields the exact same relational trace
$\mathrm{Trel}_3(|\Psi'\rangle\langle\Psi'|) = \mathrm{Trel}_3(|\Psi\rangle\langle\Psi|)$
(`qrf.tex:1260`). -/
theorem relTrace_ketBra_paradoxPsi3Aligned (n : ℕ) [NeZero n] (a b c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    relTrace G 2 1 (ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ)) =
      relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) := by
  intro G
  have hcomp (ρ : SystemMat G 3) : relTrace G 2 1 (physSuperop G 3 ρ) = relTrace G 2 1 ρ :=
    congrArg (fun L : SystemMat G 3 →ₗ[ℂ] SystemMat G 2 ↦ L ρ) (relTrace_comp_physSuperop G 2 1)
  rw [← hcomp (ketBra (paradoxPsi3Aligned n a b c θ) _),
    ← hcomp (ketBra (paradoxPsi3 n a b c θ) _), physSuperop_ketBra_paradoxPsi3Aligned]

/-! ### Part 3: Omitted $1/n$ factor (`qrf.tex:1268`), conditional state recovery, and phase -/

private theorem trace_physSuperop_ketBra_paradoxPsi2_ne_zero {n : ℕ} [NeZero n] (a b : ZMod n)
    {θ : ℝ} (hcond : 2 * (a + b) ≠ 0 ∨ Complex.exp ((θ : ℂ) * Complex.I) ≠ -1) :
    (physSuperop (Multiplicative (ZMod n)) 2
      (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ))).trace ≠ 0 := by
  by_cases hab : 2 * (a + b) = 0
  · have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ -1 := hcond.resolve_left (not_not.mpr hab)
    have hhj : (fun _ : Fin (2 - 1) ↦ Multiplicative.ofAdd (a + b)) =
        fun _ ↦ Multiplicative.ofAdd (-(a + b)) :=
      funext fun _ ↦ congrArg Multiplicative.ofAdd
        ((neg_eq_self_iff_two_mul_res (a + b)).mpr hab).symm
    have hcos_ne : Real.cos θ ≠ -1 := fun hc ↦ hexp <| by
      have hsin : Real.sin θ = 0 := by
        have hsq := Real.sin_sq_add_cos_sq θ; rw [hc] at hsq; nlinarith [sq_nonneg (Real.sin θ)]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsin]; norm_num
    have hpos_num : 0 < 1 + Real.cos θ := by
      linarith [lt_of_le_of_ne (Real.neg_one_le_cos θ) (Ne.symm hcos_ne)]
    have hneg : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have hexp_sum : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
      rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [paradoxPsi2_eq_configOfRel, physSuperop_ketBra_two_sector, Fintype.card_multiplicative,
      ZMod.card, hhj]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_ketBra,
      inner_charState_self, mul_one]
    rw [show (2 * (n : ℂ))⁻¹ + Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ)) +
          Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ)) + (2 * (n : ℂ))⁻¹ =
        (((1 + Real.cos θ) / (n : ℝ) : ℝ) : ℂ) by
      calc _ = (2 + (Complex.exp ((θ : ℂ) * Complex.I) +
              Complex.exp (-((θ : ℂ) * Complex.I)))) / (2 * (n : ℂ)) := by ring
        _ = (2 + ((2 * Real.cos θ : ℝ) : ℂ)) / (2 * (n : ℂ)) := by rw [hexp_sum]
        _ = _ := by push_cast; field_simp]
    exact_mod_cast (div_pos hpos_num (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  · rw [paradoxPsi2_eq_configOfRel, trace_physSuperop_ketBra_two_sector _ _
        ((paradoxRel2_ne_iff_res n a b).mpr hab), Fintype.card_multiplicative, ZMod.card]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))

/-- General counterexample showing `qrf.tex:1268` omits the scalar factor $1/n$: whenever
$n \ge 2$ and either $2(a + b) \neq 0$ or $e^{i\theta} \neq -1$,
$\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|) \neq
\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$. -/
theorem relTrace_ketBra_paradoxPsi3_ne_physSuperop {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (a b c : ZMod n) (θ : ℝ)
    (hcond : 2 * (a + b) ≠ 0 ∨ Complex.exp ((θ : ℂ) * Complex.I) ≠ -1) :
    let G := Multiplicative (ZMod n)
    relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) ≠
      physSuperop G 2 (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)) := by
  intro G heq
  have htr := congrArg Matrix.trace heq
  rw [relTrace_ketBra_paradoxPsi3, Matrix.trace_smul, smul_eq_mul] at htr
  have hne0 := trace_physSuperop_ketBra_paradoxPsi2_ne_zero a b hcond
  have hinv1 : (n : ℂ)⁻¹ = 1 := mul_right_cancel₀ hne0 (htr.trans (one_mul _).symm)
  have hn_nat : n = 1 := by exact_mod_cast inv_eq_one.mp hinv1
  omega

/-- Sharp repair and trace discrepancy for `qrf.tex:1268` whenever $n \ge 2$ and
$2(a + b) \neq 0$: $\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|)$ equals
$\frac{1}{n}\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$ (trace $1/n^2$) rather than
$\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$ (trace $1/n$). -/
theorem relTrace_ketBra_paradoxPsi3_missing_inv_n_counterexample {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {a b : ZMod n} (hab : 2 * (a + b) ≠ 0) (c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    let ψ := paradoxPsi2 n a b θ
    let Ψ := paradoxPsi3 n a b c θ
    relTrace G 2 1 (ketBra Ψ Ψ) = ((n : ℂ)⁻¹) • physSuperop G 2 (ketBra ψ ψ) ∧
    (relTrace G 2 1 (ketBra Ψ Ψ)).trace = ((n : ℂ) ^ 2)⁻¹ ∧
    (physSuperop G 2 (ketBra ψ ψ)).trace = (n : ℂ)⁻¹ ∧
    relTrace G 2 1 (ketBra Ψ Ψ) ≠ physSuperop G 2 (ketBra ψ ψ) := by
  intro G ψ Ψ
  have htrψ : (physSuperop G 2 (ketBra ψ ψ)).trace = (n : ℂ)⁻¹ := by
    rw [show ψ = paradoxPsi2 n a b θ from rfl, paradoxPsi2_eq_configOfRel,
      trace_physSuperop_ketBra_two_sector _ _ ((paradoxRel2_ne_iff_res n a b).mpr hab),
      Fintype.card_multiplicative, ZMod.card]
  have htrΨ : (relTrace G 2 1 (ketBra Ψ Ψ)).trace = ((n : ℂ) ^ 2)⁻¹ := by
    rw [show Ψ = paradoxPsi3 n a b c θ from rfl, relTrace_ketBra_paradoxPsi3,
      Matrix.trace_smul, smul_eq_mul, show paradoxPsi2 n a b θ = ψ from rfl, htrψ, ← mul_inv,
      ← sq]
  exact ⟨relTrace_ketBra_paradoxPsi3 n a b c θ, htrΨ, htrψ,
    relTrace_ketBra_paradoxPsi3_ne_physSuperop hn a b c θ (Or.inl hab)⟩

/-- Concrete non-vacuity witness ($n = 3, a = 1, b = 1, c = 0, \theta = 0$) satisfying all
standing hypotheses of `qrf.tex:869, 1261-1272` while refuting `qrf.tex:1268`. -/
theorem relTrace_ketBra_paradoxPsi3_missing_inv_n_witness :
    let a : ZMod 3 := 1
    let b : ZMod 3 := 1
    let c : ZMod 3 := 0
    let G := Multiplicative (ZMod 3)
    let ψ := paradoxPsi2 3 a b 0
    let Ψ := paradoxPsi3 3 a b c 0
    a ≠ 0 ∧ 2 * a ≠ 0 ∧ 2 * (a + b) ≠ 0 ∧ ‖ψ‖ = 1 ∧ ‖Ψ‖ = 1 ∧ IsAlignable Ψ ∧
    (relTrace G 2 1 (ketBra Ψ Ψ)).trace = (9 : ℂ)⁻¹ ∧
    (physSuperop G 2 (ketBra ψ ψ)).trace = (3 : ℂ)⁻¹ ∧
    relTrace G 2 1 (ketBra Ψ Ψ) ≠ physSuperop G 2 (ketBra ψ ψ) := by
  intro a b c G ψ Ψ
  have ha0 : a ≠ 0 := by decide
  have h2a : 2 * a ≠ 0 := by decide
  have h2ab : 2 * (a + b) ≠ 0 := by decide
  obtain ⟨_, htrΨ, htrψ, hne⟩ :=
    relTrace_ketBra_paradoxPsi3_missing_inv_n_counterexample (n := 3) (by omega) h2ab c 0
  refine ⟨ha0, h2a, h2ab, norm_paradoxPsi2 (Or.inl h2a) 0, norm_paradoxPsi3 (Or.inl h2a) c 0,
    isAlignable_paradoxPsi3 (Or.inl h2ab) c 0, ?_, ?_, hne⟩
  · simpa [Ψ] using htrΨ.trans (by norm_num)
  · simpa [ψ] using htrψ.trans (by norm_num)

/-- Global relational weight $\langle \Psi | \Pi_{\mathrm{phys}}^{(3)} | \Psi \rangle = 1/n$
whenever $2a \neq 0$ or $2b \neq 0$ (`qrf.tex:1272`). -/
theorem trace_ketBra_paradoxPsi3_mul_physProj {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * a ≠ 0 ∨ 2 * b ≠ 0) (c : ZMod n) (θ : ℝ) :
    (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ) *
      physProj (Multiplicative (ZMod n)) 3).trace = (n : ℂ)⁻¹ := by
  rw [trace_mul_physProj_eq, paradoxPsi3_eq_configOfRel,
    trace_physSuperop_ketBra_two_sector _ _ ((paradoxRel3_ne_iff_two_mul a b c).mpr hab),
    Fintype.card_multiplicative, ZMod.card]

/-- Global relational weight $\langle \Psi' | \Pi_{\mathrm{phys}}^{(3)} | \Psi' \rangle = 1/n$
whenever $2a \neq 0$ or $2b \neq 0$ (`qrf.tex:1272`). -/
theorem trace_ketBra_paradoxPsi3Aligned_mul_physProj {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * a ≠ 0 ∨ 2 * b ≠ 0) (c : ZMod n) (θ : ℝ) :
    (ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ) *
      physProj (Multiplicative (ZMod n)) 3).trace = (n : ℂ)⁻¹ := by
  rw [trace_mul_physProj_eq, physSuperop_ketBra_paradoxPsi3Aligned, ← trace_mul_physProj_eq]
  exact trace_ketBra_paradoxPsi3_mul_physProj hab c θ

/-- Conditional relational state of particles $1$ and $2$ from $|\Psi\rangle$ recovers
$\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$ (`qrf.tex:1272`). -/
theorem condRelState_ketBra_paradoxPsi3 {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * a ≠ 0 ∨ 2 * b ≠ 0) (c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    condRelState G 2 1 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      physSuperop G 2 (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)) := by
  intro G; dsimp only [G]
  have hnz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [condRelState_def, trace_ketBra_paradoxPsi3_mul_physProj hab, inv_inv,
    relTrace_ketBra_paradoxPsi3, smul_smul, mul_inv_cancel₀ hnz, one_smul]

/-- Conditional relational state of particles $1$ and $2$ from $|\Psi'\rangle$ also recovers
$\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$ (`qrf.tex:1272`). -/
theorem condRelState_ketBra_paradoxPsi3Aligned {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * a ≠ 0 ∨ 2 * b ≠ 0) (c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    condRelState G 2 1 (ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ)) =
      physSuperop G 2 (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)) := by
  intro G; dsimp only [G]
  have hnz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [condRelState_def, trace_ketBra_paradoxPsi3Aligned_mul_physProj hab, inv_inv,
    relTrace_ketBra_paradoxPsi3Aligned, relTrace_ketBra_paradoxPsi3, smul_smul,
    mul_inv_cancel₀ hnz, one_smul]

/-- Explicit $1/(2n)$ character expansion of the conditional relational state from $|\Psi\rangle$
(`qrf.tex:1272`). -/
theorem condRelState_ketBra_paradoxPsi3_eq_decomp {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * a ≠ 0 ∨ 2 * b ≠ 0) (c : ZMod n) (θ : ℝ) :
    let G := Multiplicative (ZMod n)
    let h : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    condRelState G 2 1 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      ((2 * (n : ℂ))⁻¹) • ketBra (charState h 1) (charState h 1) +
      (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ))) •
        ketBra (charState h 1) (charState j 1) +
      (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ))) •
        ketBra (charState j 1) (charState h 1) +
      ((2 * (n : ℂ))⁻¹) • ketBra (charState j 1) (charState j 1) := by
  intro G h j; dsimp only [G, h, j]
  rw [condRelState_ketBra_paradoxPsi3 hab, physSuperop_ketBra_paradoxPsi2]

/-- The conditional relational state from $|\Psi\rangle$ or $|\Psi'\rangle$ yields the exact
same expectation values on all two-particle relational observables $E \in
\mathcal{A}_{\mathrm{phys}}^{(2)}$ as $|\psi\rangle$. -/
theorem trace_mul_condRelState_paradoxPsi3 {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * a ≠ 0 ∨ 2 * b ≠ 0) (c : ZMod n) (θ : ℝ)
    {E : SystemMat (Multiplicative (ZMod n)) 2}
    (hE : E ∈ physSubalgebra (Multiplicative (ZMod n)) 2) :
    let G := Multiplicative (ZMod n)
    (E * condRelState G 2 1 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ))).trace =
      (E * ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)).trace ∧
    (E * condRelState G 2 1
        (ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ))).trace =
      (E * ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)).trace := by
  intro G
  have heq : (E * physSuperop G 2 (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ))).trace =
      (E * ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)).trace := by
    rw [← trace_physSuperop_mul_res, physSuperop_eq_self_iff.mpr hE]
  rw [condRelState_ketBra_paradoxPsi3 hab, condRelState_ketBra_paradoxPsi3Aligned hab]
  exact ⟨heq, heq⟩

/-- Unambiguous preservation of the relative phase $\theta$ by $\mathrm{Trel}_3$ on
$|\Psi\rangle$ and $|\Psi'\rangle$ whenever $2(a + b) \neq 0$ (`qrf.tex:1272`). -/
theorem relTrace_ketBra_paradoxPsi3_phase_preserved {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * (a + b) ≠ 0) (c : ZMod n) (θ₁ θ₂ : ℝ) :
    let G := Multiplicative (ZMod n)
    (relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ₁) (paradoxPsi3 n a b c θ₁)) =
      relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ₂) (paradoxPsi3 n a b c θ₂)) ↔
      Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I)) ∧
    (relTrace G 2 1
        (ketBra (paradoxPsi3Aligned n a b c θ₁) (paradoxPsi3Aligned n a b c θ₁)) =
      relTrace G 2 1
        (ketBra (paradoxPsi3Aligned n a b c θ₂) (paradoxPsi3Aligned n a b c θ₂)) ↔
      Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I)) := by
  intro G
  let h : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (a + b)
  let j : Fin (2 - 1) → G := fun _ ↦ Multiplicative.ofAdd (-(a + b))
  have hne : h ≠ j := (paradoxRel2_ne_iff_res n a b).mpr hab
  have heval (θ : ℝ) :
      ⟪charState j 1, Matrix.toEuclideanLin
        (relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)))
        (charState h 1)⟫_ℂ = Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ) ^ 2) := by
    have hne' : (fun _ : Fin (2 - 1) ↦ Multiplicative.ofAdd (a + b)) ≠
        fun _ ↦ Multiplicative.ofAdd (-(a + b)) := hne
    rw [relTrace_ketBra_paradoxPsi3, paradoxPsi2_eq_configOfRel, physSuperop_ketBra_two_sector,
      Fintype.card_multiplicative, ZMod.card]
    dsimp only [h, j]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      toEuclideanLin_ketBra, inner_smul_right, inner_add_right, inner_charState_self]
    rw [inner_charState_of_ne (Or.inl hne'.symm), div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hiff : relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ₁) (paradoxPsi3 n a b c θ₁)) =
      relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ₂) (paradoxPsi3 n a b c θ₂)) ↔
      Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    refine ⟨fun hrel ↦ ?_, fun hexp ↦ ?_⟩
    · have hm := congrArg (fun M ↦ ⟪charState j 1, Matrix.toEuclideanLin M (charState h 1)⟫_ℂ)
        hrel
      rw [heval θ₁, heval θ₂] at hm
      have hden : (2 * (n : ℂ) ^ 2) ≠ 0 := by
        have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); positivity
      exact (div_left_inj₀ hden).mp hm
    · have hexp_neg : Complex.exp (-((θ₁ : ℂ) * Complex.I)) =
          Complex.exp (-((θ₂ : ℂ) * Complex.I)) := by rw [Complex.exp_neg, Complex.exp_neg, hexp]
      rw [relTrace_ketBra_paradoxPsi3_eq_decomp, relTrace_ketBra_paradoxPsi3_eq_decomp, hexp,
        hexp_neg]
  refine ⟨hiff, ?_⟩
  dsimp only [G]
  rw [relTrace_ketBra_paradoxPsi3Aligned, relTrace_ketBra_paradoxPsi3Aligned]
  exact hiff

/-- Unambiguous preservation of $\theta$ by the conditional relational state of $|\Psi\rangle$
and $|\Psi'\rangle$ whenever $2(a + b) \neq 0$ (`qrf.tex:1272`). -/
theorem condRelState_ketBra_paradoxPsi3_phase_preserved {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * (a + b) ≠ 0) (c : ZMod n) (θ₁ θ₂ : ℝ) :
    let G := Multiplicative (ZMod n)
    (condRelState G 2 1 (ketBra (paradoxPsi3 n a b c θ₁) (paradoxPsi3 n a b c θ₁)) =
      condRelState G 2 1 (ketBra (paradoxPsi3 n a b c θ₂) (paradoxPsi3 n a b c θ₂)) ↔
      Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I)) ∧
    (condRelState G 2 1
        (ketBra (paradoxPsi3Aligned n a b c θ₁) (paradoxPsi3Aligned n a b c θ₁)) =
      condRelState G 2 1
        (ketBra (paradoxPsi3Aligned n a b c θ₂) (paradoxPsi3Aligned n a b c θ₂)) ↔
      Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I)) := by
  intro G
  have hab' : 2 * a ≠ 0 ∨ 2 * b ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hab (by rw [mul_add, hnot.1, hnot.2, add_zero])
  have hnz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hiff : physSuperop G 2 (ketBra (paradoxPsi2 n a b θ₁) (paradoxPsi2 n a b θ₁)) =
        physSuperop G 2 (ketBra (paradoxPsi2 n a b θ₂) (paradoxPsi2 n a b θ₂)) ↔
      relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ₁) (paradoxPsi3 n a b c θ₁)) =
        relTrace G 2 1 (ketBra (paradoxPsi3 n a b c θ₂) (paradoxPsi3 n a b c θ₂)) := by
    rw [relTrace_ketBra_paradoxPsi3, relTrace_ketBra_paradoxPsi3]
    exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective _ (inv_ne_zero hnz) h⟩
  rw [condRelState_ketBra_paradoxPsi3 hab', condRelState_ketBra_paradoxPsi3 hab',
    condRelState_ketBra_paradoxPsi3Aligned hab', condRelState_ketBra_paradoxPsi3Aligned hab',
    hiff]
  have hpres := (relTrace_ketBra_paradoxPsi3_phase_preserved hab c θ₁ θ₂).1
  exact ⟨hpres, hpres⟩

end Papers.arxiv_2011_01951
