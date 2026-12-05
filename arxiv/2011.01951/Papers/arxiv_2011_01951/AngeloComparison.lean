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

public import Papers.arxiv_2011_01951.OperationalExamples
public import Papers.arxiv_2011_01951.ParadoxStates

/-!
# Comparison to the Resolution by Angelo et al.

Formalizes Subsection 4.5 (`qrf.tex:1279-1305`) comparing the relational-trace resolution of the
third-particle paradox with the operator-embedding resolution of Angelo et al.:

1. The two-particle translation operator $T|g_1, g_2\rangle = |g_1 - 2a, g_2 + 2b\rangle$
   (`angeloT`), its unitarity, weighted center-of-mass conservation, exact expectation value
   $\langle\psi|T|\psi\rangle$ in `paradoxPsi2`, sharp validity of
   $\langle\psi|T|\psi\rangle = \frac{1}{2} e^{i\theta}$ under $4a \neq 0 \lor 4b \neq 0$, and the
   $n = 4, a = 1, b = 0, \theta = 0$ edge-case counterexample where $2(a + b) \neq 0$ holds yet
   $4a = 4b = 0$.
2. Cyclic Fourier character action (`qrf.tex:1284`) and invariant-sector action (`eqTInv`,
   `qrf.tex:1288`).
3. The relational compression $\hat\Pi_{\mathrm{phys}}(T)$ and the sharp characterization
   $\Pi_{\mathrm{inv}}(T) = \Pi_{\mathrm{alg}}(T) = \hat\Pi_{\mathrm{phys}}(T) \in
   \mathcal{A}_{\mathrm{phys}}$ iff $2(a + b) \neq 0$ (for $n \ge 2$), with counterexample at
   $n = 3, a = 1, b = 2$.
4. The three-particle embedding $T^{(3)} = T \otimes \mathbf{1}$ (`qrf.tex:1297-1301`), its action
   on configuration kets and invariant basis states $|h_1, h_2; \mathbf{1}\rangle$, and proof that
   $T_{\mathrm{inv}}$ alone does not determine the relative shift $h_2 \mapsto h_2 + 2a$ on
   particle $3$.

## Main declarations

* `Papers.arxiv_2011_01951.angeloT`, `Papers.arxiv_2011_01951.angeloT_mem_unitaryGroup`,
  `Papers.arxiv_2011_01951.inner_paradoxPsi2_angeloT`,
  `Papers.arxiv_2011_01951.inner_paradoxPsi2_angeloT_of_ne`,
  `Papers.arxiv_2011_01951.angeloT_expectation_edge_case`: two-particle translation operator
  $T$ and its expectation value in $|\psi\rangle$.
* `Papers.arxiv_2011_01951.toEuclideanLin_angeloT_charState`,
  `Papers.arxiv_2011_01951.toEuclideanLin_angeloT_charState_cyclicChar`,
  `Papers.arxiv_2011_01951.toEuclideanLin_angeloT_charState_one`: Fourier basis action.
* `Papers.arxiv_2011_01951.physSuperop_angeloT`,
  `Papers.arxiv_2011_01951.invTwirlSym_angeloT_eq_physSuperop`,
  `Papers.arxiv_2011_01951.invTwirlSym_angeloT_eq_physSuperop_iff`,
  `Papers.arxiv_2011_01951.invTwirlSym_angeloT_counterexample`: invariant projections of $T$.
* `Papers.arxiv_2011_01951.toEuclideanLin_tensorMat_angeloT_one_configKet`,
  `Papers.arxiv_2011_01951.toEuclideanLin_tensorMat_angeloT_one_charState`,
  `Papers.arxiv_2011_01951.angeloT_three_particle_shift_not_determined_by_inv`: three-particle
  embedding $T^{(3)} = T \otimes \mathbf{1}$ and non-uniqueness from $T_{\mathrm{inv}}$.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:1279-1305`): Subsection 4.5 and equation
  `eqTInv`.

## Formalization notes

* Under only the standing hypothesis $a \neq 0$ of Footnote 8 (`qrf.tex:869`), the formula
  $\langle\psi|T|\psi\rangle = \frac{1}{2} e^{i\theta}$ (`qrf.tex:1280`) additionally requires
  $4a \neq 0 \lor 4b \neq 0$ in $\mathbb{Z}_n$ (failing at $n = 4, a = 1, b = 0, \theta = 0$), and
  $\Pi_{\mathrm{inv}}(T) = \Pi_{\mathrm{alg}}(T) = \hat\Pi_{\mathrm{phys}}(T)$ (`qrf.tex:1293`)
  additionally requires $2(a + b) \neq 0$ (failing at $n = 3, a = 1, b = 2$).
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

private lemma zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma inv_sqrt2_norm_sq' :
    ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hr : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [hr, ← mul_inv]
  congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)

private lemma configOfRel_fin2' (n : ℕ) (g h : ZMod n) :
    configOfRel (N := 2) (Multiplicative.ofAdd g) (fun _ : Fin 1 ↦ Multiplicative.ofAdd h) =
      ![Multiplicative.ofAdd g, Multiplicative.ofAdd (h + g)] := by
  refine funext fun i ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · simp
  · rw [show (1 : Fin 2) = ⟨(0 : Fin 1).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ, ← ofAdd_add]
    rfl

private lemma configOfRel_fin3' (n : ℕ) (g h₁ h₂ : ZMod n) :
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

private lemma zmod_pair_eq_iff {n : ℕ} (x₁ y₁ x₂ y₂ : ZMod n) :
    (![Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁] :
        Fin 2 → Multiplicative (ZMod n)) =
      ![Multiplicative.ofAdd x₂, Multiplicative.ofAdd y₂] ↔
      x₁ = x₂ ∧ y₁ = y₂ := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.apply_eq_iff_eq]

private lemma inner_configKet_pair {n : ℕ} [NeZero n] (x₁ y₁ x₂ y₂ : ZMod n)
    [Decidable (x₁ = x₂ ∧ y₁ = y₂)] :
    ⟪configKet ![Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁],
      configKet ![Multiplicative.ofAdd x₂, Multiplicative.ofAdd y₂]⟫_ℂ =
      if x₁ = x₂ ∧ y₁ = y₂ then 1 else 0 := by
  by_cases h : x₁ = x₂ ∧ y₁ = y₂
  · simp [h]
  · have hne : (![Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁] :
        Fin 2 → Multiplicative (ZMod n)) ≠
        ![Multiplicative.ofAdd x₂, Multiplicative.ofAdd y₂] := fun hc ↦
      h ((zmod_pair_eq_iff x₁ y₁ x₂ y₂).mp hc)
    simp [h, inner_configKet_of_ne hne]

private lemma mat_entry_eq_toEuclideanLin_configKet {G : Type*} [Fintype G] [DecidableEq G]
    {N : ℕ} (A : SystemMat G N) (u v : Fin N → G) :
    A u v = Matrix.toEuclideanLin A (configKet v) u := by
  change A u v = (A *ᵥ (configKet v).ofLp) u
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v]
  · rw [configKet_apply_self, mul_one]
  · intro w _ hw; rw [configKet_apply_of_ne hw, mul_zero]
  · simp

/-! ### Angelo et al. translation operator $T$ (`qrf.tex:1280`) -/

/-- Angelo et al.'s two-particle translation operator $T$ acting on $\mathbb{Z}_n^2$ by
$T|g_1, g_2\rangle = |g_1 - 2a, g_2 + 2b\rangle$ (`qrf.tex:1280`). -/
noncomputable def angeloT (n : ℕ) (a b : ZMod n) : SystemMat (Multiplicative (ZMod n)) 2 :=
  permMat
    { toFun := fun x ↦
        ![Multiplicative.ofAdd (Multiplicative.toAdd (x 0) - 2 * a),
          Multiplicative.ofAdd (Multiplicative.toAdd (x 1) + 2 * b)]
      invFun := fun x ↦
        ![Multiplicative.ofAdd (Multiplicative.toAdd (x 0) + 2 * a),
          Multiplicative.ofAdd (Multiplicative.toAdd (x 1) - 2 * b)]
      left_inv := fun x ↦ by ext i; rcases fin2_cases i with rfl | rfl <;> simp
      right_inv := fun x ↦ by ext i; rcases fin2_cases i with rfl | rfl <;> simp }

/-- Defining permutation-matrix formula for `angeloT`. -/
theorem angeloT_def (n : ℕ) (a b : ZMod n) :
    angeloT n a b =
      permMat
        { toFun := fun x ↦
            ![Multiplicative.ofAdd (Multiplicative.toAdd (x 0) - 2 * a),
              Multiplicative.ofAdd (Multiplicative.toAdd (x 1) + 2 * b)]
          invFun := fun x ↦
            ![Multiplicative.ofAdd (Multiplicative.toAdd (x 0) + 2 * a),
              Multiplicative.ofAdd (Multiplicative.toAdd (x 1) - 2 * b)]
          left_inv := fun x ↦ by ext i; rcases fin2_cases i with rfl | rfl <;> simp
          right_inv := fun x ↦ by ext i; rcases fin2_cases i with rfl | rfl <;> simp } := by
  rfl

/-- Action of `angeloT n a b` on any two-particle configuration ket $|x_0, x_1\rangle$. -/
@[simp]
theorem toEuclideanLin_angeloT_configKet (n : ℕ) [NeZero n] (a b : ZMod n)
    (x : Fin 2 → Multiplicative (ZMod n)) :
    Matrix.toEuclideanLin (angeloT n a b) (configKet x) =
      configKet
        ![Multiplicative.ofAdd (Multiplicative.toAdd (x 0) - 2 * a),
          Multiplicative.ofAdd (Multiplicative.toAdd (x 1) + 2 * b)] := by
  rw [angeloT_def, toEuclideanLin_permMat_configKet]
  rfl

/-- Action of `angeloT n a b` on an explicit configuration pair $|g_1, g_2\rangle$. -/
theorem toEuclideanLin_angeloT_configKet_pair (n : ℕ) [NeZero n] (a b g₁ g₂ : ZMod n) :
    Matrix.toEuclideanLin (angeloT n a b)
        (configKet ![Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂]) =
      configKet ![Multiplicative.ofAdd (g₁ - 2 * a), Multiplicative.ofAdd (g₂ + 2 * b)] := by
  simp

/-- The translation operator `angeloT n a b` is unitary. -/
theorem angeloT_mem_unitaryGroup (n : ℕ) [NeZero n] (a b : ZMod n) :
    angeloT n a b ∈ Matrix.unitaryGroup (Fin 2 → Multiplicative (ZMod n)) ℂ := by
  rw [angeloT_def]
  exact permMat_mem_unitaryGroup _

/-- The translation $T|g_1, g_2\rangle = |g_1 - 2a, g_2 + 2b\rangle$ preserves the weighted
coordinate $b g_1 + a g_2$ (center of mass when $a = b$). -/
theorem angeloT_preserves_weightedSum {n : ℕ} [NeZero n] {a b g₁ g₂ g₁' g₂' : ZMod n}
    (h : Matrix.toEuclideanLin (angeloT n a b)
      (configKet ![Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂]) =
      configKet ![Multiplicative.ofAdd g₁', Multiplicative.ofAdd g₂']) :
    b * g₁' + a * g₂' = b * g₁ + a * g₂ := by
  rw [toEuclideanLin_angeloT_configKet_pair] at h
  have heq := (zmod_pair_eq_iff _ _ _ _).mp (configKet_injective h)
  rw [← heq.1, ← heq.2]
  ring

/-- Exact expectation value $\langle\psi|T|\psi\rangle$ of `angeloT n a b` in `paradoxPsi2` for
all $n \ge 1$ and $a, b \in \mathbb{Z}_n$. -/
theorem inner_paradoxPsi2_angeloT (n : ℕ) [NeZero n] (a b : ZMod n) (θ : ℝ) :
    ⟪paradoxPsi2 n a b θ,
        Matrix.toEuclideanLin (angeloT n a b) (paradoxPsi2 n a b θ)⟫_ℂ =
      (2 : ℂ)⁻¹ *
        ((if 2 * a = 0 ∧ 2 * b = 0 then (2 : ℂ) else 0) +
          Complex.exp ((θ : ℂ) * Complex.I) +
          if 4 * a = 0 ∧ 4 * b = 0 then Complex.exp (-((θ : ℂ) * Complex.I)) else 0) := by
  classical
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let x₁ : Fin 2 → Multiplicative (ZMod n) := ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b]
  let x₂ : Fin 2 → Multiplicative (ZMod n) := ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)]
  let y₁ : Fin 2 → Multiplicative (ZMod n) :=
    ![Multiplicative.ofAdd (-a - 2 * a), Multiplicative.ofAdd (b + 2 * b)]
  have hTx1 : Matrix.toEuclideanLin (angeloT n a b) (configKet x₁) = configKet y₁ := by
    simp [x₁, y₁]
  have hTx2 : Matrix.toEuclideanLin (angeloT n a b) (configKet x₂) = configKet x₁ := by
    rw [toEuclideanLin_angeloT_configKet_pair]
    congr 1; refine funext fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl <;> exact congrArg Multiplicative.ofAdd (by ring)
  have heq1 : (-a = -a - 2 * a ∧ b = b + 2 * b) ↔ (2 * a = 0 ∧ 2 * b = 0) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination -h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination -h2⟩⟩
  have heq2 : (a = -a - 2 * a ∧ -b = b + 2 * b) ↔ (4 * a = 0 ∧ 4 * b = 0) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination -h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination -h2⟩⟩
  have heq3 : (a = -a ∧ -b = b) ↔ (2 * a = 0 ∧ 2 * b = 0) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination -h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination -h2⟩⟩
  have h11 : ⟪configKet x₁, configKet y₁⟫_ℂ = if 2 * a = 0 ∧ 2 * b = 0 then (1 : ℂ) else 0 := by
    rw [inner_configKet_pair]; simp only [heq1]
  have h21 : ⟪configKet x₂, configKet y₁⟫_ℂ = if 4 * a = 0 ∧ 4 * b = 0 then (1 : ℂ) else 0 := by
    rw [inner_configKet_pair]; simp only [heq2]
  have h2x : ⟪configKet x₂, configKet x₁⟫_ℂ = if 2 * a = 0 ∧ 2 * b = 0 then (1 : ℂ) else 0 := by
    rw [inner_configKet_pair]; simp only [heq3]
  have hste : star e = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  have heee : star e * e = 1 := by
    rw [hste, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hss : star s * s = (2 : ℂ)⁻¹ := by
    dsimp only [s]; rw [mul_comm]; exact inv_sqrt2_norm_sq'
  rw [paradoxPsi2_def]
  change ⟪s • (configKet x₁ + e • configKet x₂),
      Matrix.toEuclideanLin (angeloT n a b) (s • (configKet x₁ + e • configKet x₂))⟫_ℂ = _
  rw [map_smul, map_add, map_smul, hTx1, hTx2, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_left,
    inner_smul_left, inner_smul_right, h11, h21, h2x, inner_configKet_self, mul_one]
  simp only [starRingEnd_apply]
  calc
    star s * (s * _)
      = (star s * s) *
          ((if 2 * a = 0 ∧ 2 * b = 0 then (1 : ℂ) else 0) + e * 1 +
            star e * (if 4 * a = 0 ∧ 4 * b = 0 then (1 : ℂ) else 0) +
            (star e * e) * (if 2 * a = 0 ∧ 2 * b = 0 then (1 : ℂ) else 0)) := by ring
    _ = (2 : ℂ)⁻¹ *
          ((if 2 * a = 0 ∧ 2 * b = 0 then (2 : ℂ) else 0) + e +
            if 4 * a = 0 ∧ 4 * b = 0 then Complex.exp (-((θ : ℂ) * Complex.I)) else 0) := by
          rw [hss, heee, hste]; congr 1; split_ifs <;> ring

/-- Under $4a \neq 0 \lor 4b \neq 0$ in $\mathbb{Z}_n$,
$\langle\psi|T|\psi\rangle = \frac{1}{2} e^{i\theta}$ (`qrf.tex:1280`). -/
theorem inner_paradoxPsi2_angeloT_of_ne {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 4 * a ≠ 0 ∨ 4 * b ≠ 0) (θ : ℝ) :
    ⟪paradoxPsi2 n a b θ,
        Matrix.toEuclideanLin (angeloT n a b) (paradoxPsi2 n a b θ)⟫_ℂ =
      (2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := by
  have h4 : ¬ (4 * a = 0 ∧ 4 * b = 0) := not_and_or.mpr hab
  have h2 : ¬ (2 * a = 0 ∧ 2 * b = 0) := fun ⟨ha, hb⟩ ↦
    h4 ⟨by linear_combination 2 * ha, by linear_combination 2 * hb⟩
  rw [inner_paradoxPsi2_angeloT, ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h4 h)), zero_add, add_zero]

/-- Edge case ($n = 4, a = 1, b = 0, \theta = 0$): even though $a \neq 0$, $2a \neq 0$, and
$2(a + b) \neq 0$ (so `paradoxPsi2` has unit norm and is alignable), $4a = 0$ and $4b = 0$ in
$\mathbb{Z}_4$, causing $|-3a, 3b\rangle = |a, -b\rangle$ and yielding expectation value
$1 \neq \frac{1}{2}$. -/
theorem angeloT_expectation_edge_case :
    let a : ZMod 4 := 1
    let b : ZMod 4 := 0
    a ≠ 0 ∧ 2 * a ≠ 0 ∧ 2 * (a + b) ≠ 0 ∧ 4 * a = 0 ∧ 4 * b = 0 ∧
    ‖paradoxPsi2 4 a b 0‖ = 1 ∧
    ⟪paradoxPsi2 4 a b 0,
      Matrix.toEuclideanLin (angeloT 4 a b) (paradoxPsi2 4 a b 0)⟫_ℂ = 1 ∧
    ⟪paradoxPsi2 4 a b 0,
      Matrix.toEuclideanLin (angeloT 4 a b) (paradoxPsi2 4 a b 0)⟫_ℂ ≠
      (2 : ℂ)⁻¹ * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
  intro a b
  have ha0 : a ≠ 0 := by decide
  have h2a : 2 * a ≠ 0 := by decide
  have h2ab : 2 * (a + b) ≠ 0 := by decide
  have h4a : 4 * a = 0 := by decide
  have h4b : 4 * b = 0 := by decide
  have hnorm : ‖paradoxPsi2 4 a b 0‖ = 1 := norm_paradoxPsi2 (Or.inl h2a) 0
  have hexp : ⟪paradoxPsi2 4 a b 0,
      Matrix.toEuclideanLin (angeloT 4 a b) (paradoxPsi2 4 a b 0)⟫_ℂ = 1 := by
    rw [inner_paradoxPsi2_angeloT]
    have h2 : ¬ (2 * a = 0 ∧ 2 * b = 0) := fun h ↦ h2a h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨h4a, h4b⟩))]
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, zero_add]
    norm_num
  refine ⟨ha0, h2a, h2ab, h4a, h4b, hnorm, hexp, ?_⟩
  rw [hexp]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  norm_num

/-! ### Cyclic Fourier basis action (`qrf.tex:1284, 1288`) -/

/-- Action of `angeloT n a b` on any two-particle character eigenstate $|h; \chi\rangle$. -/
theorem toEuclideanLin_angeloT_charState (n : ℕ) [NeZero n] (a b h : ZMod n)
    (χ : MulChar (Multiplicative (ZMod n)) ℂ) :
    Matrix.toEuclideanLin (angeloT n a b)
        (charState (N := 2) (fun _ ↦ Multiplicative.ofAdd h) χ) =
      χ (Multiplicative.ofAdd (-2 * a)) •
        charState (N := 2) (fun _ ↦ Multiplicative.ofAdd (h + 2 * a + 2 * b)) χ := by
  rw [charState_def, charState_def, map_smul, map_sum, smul_comm]
  congr 1
  rw [(Equiv.sum_comp (Multiplicative.ofAdd (α := ZMod n)) _).symm,
    (Equiv.sum_comp (Multiplicative.ofAdd (α := ZMod n)) _).symm, Finset.smul_sum]
  refine (Equiv.sum_comp (Equiv.addRight (2 * a)) _).symm.trans ?_
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Equiv.coe_addRight, map_smul, configOfRel_fin2', toEuclideanLin_angeloT_configKet_pair,
    configOfRel_fin2', smul_smul]
  have hcfg :
      (![Multiplicative.ofAdd (g + 2 * a - 2 * a),
          Multiplicative.ofAdd (h + (g + 2 * a) + 2 * b)] :
          Fin 2 → Multiplicative (ZMod n)) =
        ![Multiplicative.ofAdd g, Multiplicative.ofAdd (h + 2 * a + 2 * b + g)] := by
    refine funext fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl <;> exact congrArg Multiplicative.ofAdd (by ring)
  have hχ : χ (Multiplicative.ofAdd (g + 2 * a))⁻¹ =
      χ (Multiplicative.ofAdd (-2 * a)) * χ (Multiplicative.ofAdd g)⁻¹ := by
    have heq : (Multiplicative.ofAdd (g + 2 * a))⁻¹ =
        Multiplicative.ofAdd (-2 * a) * (Multiplicative.ofAdd g)⁻¹ := by
      apply Multiplicative.toAdd.injective; simp [add_comm]
    rw [heq, map_mul]
  rw [hcfg, hχ]

/-- Fourier character action $T|h; \chi_k\rangle = \chi_k(-2a)|h + 2a + 2b; \chi_k\rangle$
(`qrf.tex:1284`). -/
theorem toEuclideanLin_angeloT_charState_cyclicChar (n : ℕ) [NeZero n] (a b h k : ZMod n) :
    Matrix.toEuclideanLin (angeloT n a b)
        (charState (N := 2) (fun _ ↦ Multiplicative.ofAdd h) (cyclicChar n k)) =
      cyclicChar n k (Multiplicative.ofAdd (-2 * a)) •
        charState (N := 2) (fun _ ↦ Multiplicative.ofAdd (h + 2 * a + 2 * b))
          (cyclicChar n k) :=
  toEuclideanLin_angeloT_charState n a b h (cyclicChar n k)

/-- Invariant-sector action $T|h; \mathbf{1}\rangle = |h + 2a + 2b; \mathbf{1}\rangle$
(`eqTInv`, `qrf.tex:1288`). -/
theorem toEuclideanLin_angeloT_charState_one (n : ℕ) [NeZero n] (a b h : ZMod n) :
    Matrix.toEuclideanLin (angeloT n a b)
        (charState (N := 2) (fun _ ↦ Multiplicative.ofAdd h) 1) =
      charState (N := 2) (fun _ ↦ Multiplicative.ofAdd (h + 2 * a + 2 * b)) 1 := by
  rw [toEuclideanLin_angeloT_charState, MulChar.one_apply (Group.isUnit _), one_smul]

/-! ### Invariant projections of $T$ (`qrf.tex:1291-1295`) -/

/-- Explicit relational compression $\hat\Pi_{\mathrm{phys}}(T) = \sum_{h \in \mathbb{Z}_n}
|h + 2a + 2b; \mathbf{1}\rangle\langle h; \mathbf{1}|$. -/
theorem physSuperop_angeloT (n : ℕ) [NeZero n] (a b : ZMod n) :
    physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) =
      ∑ h : ZMod n,
        ketBra
          (charState (N := 2) (fun _ ↦ Multiplicative.ofAdd (h + 2 * a + 2 * b)) 1)
          (charState (N := 2) (fun _ ↦ Multiplicative.ofAdd h) 1) := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun j χ ↦ ?_
  have hj : j = fun _ : Fin 1 ↦ Multiplicative.ofAdd (Multiplicative.toAdd (j 0)) := by
    ext i; fin_cases i; simp
  rw [physSuperop_eq_physProj_conj, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_physProj_charState, map_sum, LinearMap.sum_apply]
  by_cases hχ : χ = 1
  · subst hχ
    simp only [↓reduceIte]
    conv_lhs => rw [hj]
    rw [toEuclideanLin_angeloT_charState_one, toEuclideanLin_physProj_charState]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (Multiplicative.toAdd (j 0))]
    · rw [toEuclideanLin_ketBra, ← hj, inner_charState_self, one_smul]
    · intro h _ hh
      have hne : (fun _ : Fin 1 ↦ Multiplicative.ofAdd h) ≠ j := fun hc ↦
        hh (by simpa using congrArg Multiplicative.toAdd (congrFun hc 0))
      rw [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hne), zero_smul]
    · simp
  · simp only [hχ, ↓reduceIte, map_zero]
    symm
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inr (Ne.symm hχ)), zero_smul]

/-- $T_{\mathrm{inv}} = \hat\Pi_{\mathrm{phys}}(T)$ satisfies Eq. `eqTInv`
(`qrf.tex:1288, 1295`). -/
theorem toEuclideanLin_physSuperop_angeloT_charState_one (n : ℕ) [NeZero n] (a b h : ZMod n) :
    Matrix.toEuclideanLin (physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b))
        (charState (N := 2) (fun _ ↦ Multiplicative.ofAdd h) 1) =
      charState (N := 2) (fun _ ↦ Multiplicative.ofAdd (h + 2 * a + 2 * b)) 1 := by
  classical
  rw [physSuperop_eq_physProj_conj, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_physProj_charState, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc),
    toEuclideanLin_angeloT_charState_one, toEuclideanLin_physProj_charState,
    ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)]

/-- Under $2(a + b) \neq 0$ in $\mathbb{Z}_n$, $\Pi_{\mathrm{inv}}(T) = \Pi_{\mathrm{alg}}(T) =
\hat\Pi_{\mathrm{phys}}(T) \in \mathcal{A}_{\mathrm{phys}}$ (`qrf.tex:1293`). -/
theorem invTwirlSym_angeloT_eq_physSuperop {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * (a + b) ≠ 0) :
    invTwirlSym (Multiplicative (ZMod n)) 2 (angeloT n a b) =
      algProj (Multiplicative (ZMod n)) 2 (angeloT n a b) ∧
    algProj (Multiplicative (ZMod n)) 2 (angeloT n a b) =
      physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) ∧
    physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) ∈
      physSubalgebra (Multiplicative (ZMod n)) 2 := by
  classical
  have hinv : invTwirlSym (Multiplicative (ZMod n)) 2 (angeloT n a b) =
      physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) := by
    rw [invTwirlSym_eq_decomp]
    refine (congrArg (physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) + ·) ?_).trans
      (add_zero _)
    refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun χ _ ↦ ?_
    have hj : h = fun _ : Fin 1 ↦ Multiplicative.ofAdd (Multiplicative.toAdd (h 0)) := by
      ext i; fin_cases i; simp
    have hne : h ≠ fun _ : Fin 1 ↦
        Multiplicative.ofAdd (Multiplicative.toAdd (h 0) + 2 * a + 2 * b) := by
      intro hc
      have h0 := congrArg Multiplicative.toAdd (congrFun hc 0)
      simp only [toAdd_ofAdd] at h0
      exact hab (by linear_combination -h0)
    have hT := toEuclideanLin_angeloT_charState n a b (Multiplicative.toAdd (h 0)) χ
    rw [← hj] at hT
    rw [hT, inner_smul_right, inner_charState_of_ne (Or.inl hne), mul_zero, zero_smul]
  have halg : algProj (Multiplicative (ZMod n)) 2 (angeloT n a b) =
      physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) := by
    calc
      algProj (Multiplicative (ZMod n)) 2 (angeloT n a b)
        = ((algProj (Multiplicative (ZMod n)) 2).comp
            (invTwirlSym (Multiplicative (ZMod n)) 2)) (angeloT n a b) := by
              rw [algProj_comp_invTwirlSym]
      _ = algProj (Multiplicative (ZMod n)) 2
            (invTwirlSym (Multiplicative (ZMod n)) 2 (angeloT n a b)) := rfl
      _ = algProj (Multiplicative (ZMod n)) 2
            (physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b)) := by rw [hinv]
      _ = physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) :=
            algProj_eq_self_iff.mpr (mem_algSubalgebra_iff.mpr
              ⟨physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b),
                physSuperop_mem_physSubalgebra _, fun _ ↦ 0, by simp⟩)
  exact ⟨hinv.trans halg.symm, halg, physSuperop_mem_physSubalgebra _⟩

private lemma cyclicChar_one_ne_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    cyclicChar n 1 ≠ 1 := by
  intro h1
  have hval : (Multiplicative.ofAdd (1 : ZMod n)) = 1 := by
    apply (cyclicCharEquiv n).injective
    rw [cyclicCharEquiv_apply, h1, map_one]
  have h10 : ((1 : ℕ) : ZMod n) = 0 := by simpa using congrArg Multiplicative.toAdd hval
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp h10)
  omega

private lemma toEuclideanLin_invTwirlSym_angeloT_of_eq_zero {n : ℕ} [NeZero n]
    {a b h : ZMod n} (hab : 2 * (a + b) = 0)
    {χ : MulChar (Multiplicative (ZMod n)) ℂ} (hχ : χ ≠ 1) :
    Matrix.toEuclideanLin (invTwirlSym (Multiplicative (ZMod n)) 2 (angeloT n a b))
        (charState (N := 2) (fun _ ↦ Multiplicative.ofAdd h) χ) =
      χ (Multiplicative.ofAdd (-2 * a)) •
        charState (N := 2) (fun _ ↦ Multiplicative.ofAdd h) χ := by
  classical
  let h₀ : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd h
  have h0 : h + 2 * a + 2 * b = h := by linear_combination hab
  have hfn : (fun _ : Fin 1 ↦ Multiplicative.ofAdd (h + 2 * a + 2 * b)) = h₀ :=
    funext fun _ ↦ congrArg Multiplicative.ofAdd h0
  have hT : Matrix.toEuclideanLin (angeloT n a b) (charState (N := 2) h₀ χ) =
      χ (Multiplicative.ofAdd (-2 * a)) • charState (N := 2) h₀ χ := by
    have ht := toEuclideanLin_angeloT_charState n a b h χ
    rwa [hfn] at ht
  have hp : Matrix.toEuclideanLin
      (physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b)) (charState (N := 2) h₀ χ) = 0 := by
    rw [physSuperop_eq_physProj_conj, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_physProj_charState, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hχ),
      map_zero, map_zero]
  rw [invTwirlSym_eq_decomp, map_add, LinearMap.add_apply, hp, zero_add, map_sum,
    LinearMap.sum_apply, Finset.sum_eq_single h₀]
  · rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single χ]
    · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra, inner_charState_self, one_smul,
        hT, inner_smul_right, inner_charState_self, mul_one]
    · intro χ' _ hχ'
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
        inner_charState_of_ne (Or.inr hχ'), zero_smul, smul_zero]
    · intro hnmem; exact absurd (Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ χ⟩) hnmem
  · intro j _ hj
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun χ' _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
      inner_charState_of_ne (Or.inl hj), zero_smul, smul_zero]
  · simp

/-- Sharp characterization for $n \ge 2$: $\Pi_{\mathrm{inv}}(T) = \hat\Pi_{\mathrm{phys}}(T)$
if and only if $2(a + b) \neq 0$ in $\mathbb{Z}_n$. -/
theorem invTwirlSym_angeloT_eq_physSuperop_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a b : ZMod n) :
    invTwirlSym (Multiplicative (ZMod n)) 2 (angeloT n a b) =
      physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) ↔ 2 * (a + b) ≠ 0 := by
  refine ⟨fun heq hab ↦ ?_, fun hab ↦
    (invTwirlSym_angeloT_eq_physSuperop hab).1.trans
      (invTwirlSym_angeloT_eq_physSuperop hab).2.1⟩
  classical
  let h₀ : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd 0
  let χ : MulChar (Multiplicative (ZMod n)) ℂ := cyclicChar n 1
  have hχ : χ ≠ 1 := cyclicChar_one_ne_one hn
  have hact := congrArg (fun M ↦ Matrix.toEuclideanLin M (charState h₀ χ)) heq
  have hrhs : Matrix.toEuclideanLin
      (physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b)) (charState h₀ χ) = 0 := by
    rw [physSuperop_eq_physProj_conj, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_physProj_charState, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hχ),
      map_zero, map_zero]
  rw [toEuclideanLin_invTwirlSym_angeloT_of_eq_zero hab hχ, hrhs] at hact
  have hnz : χ (Multiplicative.ofAdd (-2 * a)) ≠ 0 := by
    simp only [χ, cyclicChar_apply]; exact Complex.exp_ne_zero _
  have hket0 : charState (N := 2) h₀ χ = 0 := (smul_eq_zero.mp hact).resolve_left hnz
  have hnorm := norm_charState (N := 2) h₀ χ
  rw [hket0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Counterexample ($n = 3, a = 1, b = 2$): even though $a \neq 0$ and $2a \neq 0$, we have
$2(a + b) = 0$, and $\Pi_{\mathrm{inv}}(T)$, $\Pi_{\mathrm{alg}}(T)$, and
$\hat\Pi_{\mathrm{phys}}(T)$ are pairwise distinct; moreover
$\Pi_{\mathrm{inv}}(T) \notin \mathcal{A}_{\mathrm{alg}}$. -/
theorem invTwirlSym_angeloT_counterexample :
    let a : ZMod 3 := 1
    let b : ZMod 3 := 2
    let T := angeloT 3 a b
    a ≠ 0 ∧ 2 * a ≠ 0 ∧ 2 * (a + b) = 0 ∧
    invTwirlSym (Multiplicative (ZMod 3)) 2 T ≠
      algProj (Multiplicative (ZMod 3)) 2 T ∧
    algProj (Multiplicative (ZMod 3)) 2 T ≠
      physSuperop (Multiplicative (ZMod 3)) 2 T ∧
    invTwirlSym (Multiplicative (ZMod 3)) 2 T ≠
      physSuperop (Multiplicative (ZMod 3)) 2 T ∧
    invTwirlSym (Multiplicative (ZMod 3)) 2 T ∉
      algSubalgebra (Multiplicative (ZMod 3)) 2 := by
  classical
  intro a b T
  have ha0 : a ≠ 0 := by decide
  have h2a : 2 * a ≠ 0 := by decide
  have h2ab : 2 * (a + b) = 0 := by decide
  let h₀ : Fin 1 → Multiplicative (ZMod 3) := fun _ ↦ Multiplicative.ofAdd 0
  let χ₁ : MulChar (Multiplicative (ZMod 3)) ℂ := cyclicChar 3 1
  let χ₂ : MulChar (Multiplicative (ZMod 3)) ℂ := cyclicChar 3 2
  have hχ₁ : χ₁ ≠ 1 := cyclicChar_one_ne_one (by decide)
  have hχ₂ : χ₂ ≠ 1 := by
    intro h1
    have heq : cyclicCharEquiv 3 (Multiplicative.ofAdd (2 : ZMod 3)) =
        cyclicCharEquiv 3 (1 : Multiplicative (ZMod 3)) := by
      rw [cyclicCharEquiv_apply, map_one]; exact h1
    have h20 : ((2 : ℕ) : ZMod 3) = 0 := by
      simpa using congrArg Multiplicative.toAdd ((cyclicCharEquiv 3).injective heq)
    exact (by decide : ((2 : ℕ) : ZMod 3) ≠ 0) h20
  have hχ₁_val : χ₁ (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h1
    apply hχ₁
    refine MulChar.ext fun u ↦ ?_
    rcases zmod3_cases (Multiplicative.toAdd (u : Multiplicative (ZMod 3))) with h | h | h
    · have hu1 : (u : Multiplicative (ZMod 3)) = 1 :=
        Multiplicative.toAdd.injective (by simpa using h)
      rw [hu1, MulChar.map_one, MulChar.map_one]
    · have hu1 : (u : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 1 :=
        Multiplicative.toAdd.injective (by simpa using h)
      rw [hu1, h1, MulChar.one_apply (Group.isUnit _)]
    · have hu2 : (u : Multiplicative (ZMod 3)) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 :=
        Multiplicative.toAdd.injective (by rw [toAdd_mul, toAdd_ofAdd, h]; decide)
      rw [hu2, map_mul, h1, mul_one, MulChar.one_apply (Group.isUnit _)]
  have hm2a : (-2 * a : ZMod 3) = 1 := by decide
  have h0_shift : (0 + 2 * a + 2 * b : ZMod 3) = 0 := by decide
  have hfn : (fun _ : Fin 1 ↦ Multiplicative.ofAdd (0 + 2 * a + 2 * b)) = h₀ :=
    funext fun _ ↦ congrArg Multiplicative.ofAdd h0_shift
  have hT_act (χ : MulChar (Multiplicative (ZMod 3)) ℂ) :
      Matrix.toEuclideanLin T (charState (N := 2) h₀ χ) =
        χ (Multiplicative.ofAdd 1) • charState (N := 2) h₀ χ := by
    have ht := toEuclideanLin_angeloT_charState 3 a b 0 χ
    rwa [hm2a, hfn] at ht
  have hinv_diag (χ : MulChar (Multiplicative (ZMod 3)) ℂ) (hχ : χ ≠ 1) :
      ⟪charState h₀ χ,
        Matrix.toEuclideanLin (invTwirlSym (Multiplicative (ZMod 3)) 2 T)
          (charState h₀ χ)⟫_ℂ = χ (Multiplicative.ofAdd 1) := by
    rw [toEuclideanLin_invTwirlSym_angeloT_of_eq_zero h2ab hχ, hm2a, inner_smul_right,
      inner_charState_self, mul_one]
  have hnot_alg : invTwirlSym (Multiplicative (ZMod 3)) 2 T ∉
      algSubalgebra (Multiplicative (ZMod 3)) 2 := by
    intro hmem
    rcases mem_algSubalgebra_iff.mp hmem with ⟨B, hB, c, hdecomp⟩
    have hcoeff (χ : MulChar (Multiplicative (ZMod 3)) ℂ) (hχ : χ ≠ 1) :
        ⟪charState h₀ χ,
          Matrix.toEuclideanLin (invTwirlSym (Multiplicative (ZMod 3)) 2 T)
            (charState h₀ χ)⟫_ℂ = c h₀ := by
      rw [hdecomp, map_add, LinearMap.add_apply,
        (mem_physSubalgebra_iff.mp hB).2 _ (charState_mem_orthogonal_physSubspace h₀ hχ),
        zero_add, map_sum, LinearMap.sum_apply, Finset.sum_eq_single h₀]
      · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_nonTrivSectorProj_charState,
          ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc ⟨rfl, hχ⟩)), inner_smul_right,
          inner_charState_self, mul_one]
      · intro h _ hh
        rw [map_smul, LinearMap.smul_apply, toEuclideanLin_nonTrivSectorProj_charState,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 hh), smul_zero]
      · simp
    have h1 := (hinv_diag χ₁ hχ₁).symm.trans (hcoeff χ₁ hχ₁)
    have h2 := (hinv_diag χ₂ hχ₂).symm.trans (hcoeff χ₂ hχ₂)
    have hχ₂_sq : χ₂ (Multiplicative.ofAdd 1) =
        χ₁ (Multiplicative.ofAdd 1) * χ₁ (Multiplicative.ofAdd 1) := by
      have hmul : Multiplicative.ofAdd (2 : ZMod 3) =
          Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) := by
        apply Multiplicative.toAdd.injective; decide
      have heq : χ₂ = χ₁ * χ₁ := by
        dsimp only [χ₁, χ₂]
        rw [← cyclicCharEquiv_apply 3 2, ← cyclicCharEquiv_apply 3 1, ← map_mul, ← hmul]
      rw [heq, MulChar.mul_apply]
    have h12 : χ₁ (Multiplicative.ofAdd 1) = χ₂ (Multiplicative.ofAdd 1) := h1.trans h2.symm
    rw [hχ₂_sq] at h12
    have hnz : χ₁ (Multiplicative.ofAdd 1) ≠ 0 := by
      simp only [χ₁, cyclicChar_apply]; exact Complex.exp_ne_zero _
    exact hχ₁_val (mul_left_cancel₀ hnz (by simpa [mul_one] using h12)).symm
  have hne_inv_alg : invTwirlSym (Multiplicative (ZMod 3)) 2 T ≠
      algProj (Multiplicative (ZMod 3)) 2 T := fun hc ↦
    hnot_alg (hc ▸ algProj_mem_algSubalgebra T)
  have hne_inv_phys : invTwirlSym (Multiplicative (ZMod 3)) 2 T ≠
      physSuperop (Multiplicative (ZMod 3)) 2 T := fun hc ↦
    hnot_alg (hc ▸ mem_algSubalgebra_iff.mpr
      ⟨physSuperop (Multiplicative (ZMod 3)) 2 T, physSuperop_mem_physSubalgebra T,
        fun _ ↦ 0, by simp⟩)
  have hne_alg_phys : algProj (Multiplicative (ZMod 3)) 2 T ≠
      physSuperop (Multiplicative (ZMod 3)) 2 T := by
    intro hc
    have hd := congrArg
      (fun M ↦ ⟪charState h₀ χ₁, Matrix.toEuclideanLin M (charState h₀ χ₁)⟫_ℂ) hc
    have hp : ⟪charState h₀ χ₁,
        Matrix.toEuclideanLin (physSuperop (Multiplicative (ZMod 3)) 2 T) (charState h₀ χ₁)⟫_ℂ =
        0 := by
      rw [physSuperop_eq_physProj_conj, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        toEuclideanLin_physProj_charState, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hχ₁),
        map_zero, map_zero, inner_zero_right]
    have hcard : ¬ Fintype.card (Multiplicative (ZMod 3)) ≤ 1 := by simp
    have htr : (nonTrivSectorProj h₀ * T).trace = -1 := by
      have : NeZero (Monoid.exponent (Multiplicative (ZMod 3))ˣ) :=
        ⟨Monoid.exponent_ne_zero_of_finite⟩
      have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative (ZMod 3))ˣ) :=
        MulChar.hasEnoughRootsOfUnity_complex _
      have hsum_all :
          (∑ χ : MulChar (Multiplicative (ZMod 3)) ℂ, χ (Multiplicative.ofAdd 1)) = 0 := by
        rw [MulChar.sum_apply_eq_ite]
        have hne1 : (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := fun h1 ↦
          (by decide : (1 : ZMod 3) ≠ 0) (by simpa using congrArg Multiplicative.toAdd h1)
        simp [hne1]
      have hsplit : (∑ χ ∈ Finset.univ.erase (1 : MulChar (Multiplicative (ZMod 3)) ℂ),
            χ (Multiplicative.ofAdd 1)) + (1 : ℂ) = 0 := by
        have hs := Finset.sum_erase_add Finset.univ
          (fun χ : MulChar (Multiplicative (ZMod 3)) ℂ ↦ χ (Multiplicative.ofAdd 1))
          (Finset.mem_univ 1)
        rwa [MulChar.one_apply (Group.isUnit _), hsum_all] at hs
      have htr_sum : (nonTrivSectorProj h₀ * T).trace =
          ∑ χ ∈ Finset.univ.erase (1 : MulChar (Multiplicative (ZMod 3)) ℂ),
            χ (Multiplicative.ofAdd 1) := by
        rw [← nonTrivSectorProj_conjTranspose (G := Multiplicative (ZMod 3)) (N := 2) h₀,
          ← hsInner_def, nonTrivSectorProj_def]
        dsimp only
        change hsInner (∑ χ ∈ Finset.univ.erase (1 : MulChar (Multiplicative (ZMod 3)) ℂ),
          ketBra (charState h₀ χ) (charState h₀ χ)) T = _
        rw [hsInner_def, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [← hsInner_def, hsInner_ketBra_left, hT_act χ, inner_smul_right,
          inner_charState_self, mul_one]
      exact htr_sum.trans (eq_neg_of_add_eq_zero_left hsplit)
    have ha : ⟪charState h₀ χ₁,
        Matrix.toEuclideanLin (algProj (Multiplicative (ZMod 3)) 2 T) (charState h₀ χ₁)⟫_ℂ =
        -(2 : ℂ)⁻¹ := by
      rw [algProj_apply, map_add, LinearMap.add_apply, inner_add_right,
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcard),
        toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_physProj_charState,
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc hχ₁), map_zero, map_zero, inner_zero_right,
        zero_add, map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single h₀]
      · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_nonTrivSectorProj_charState,
          ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc ⟨rfl, hχ₁⟩)), inner_smul_right,
          inner_charState_self, mul_one, htr]
        simp only [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat]
        norm_num
      · intro h _ hh
        rw [map_smul, LinearMap.smul_apply, toEuclideanLin_nonTrivSectorProj_charState,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 hh), smul_zero, inner_zero_right]
      · simp
    rw [ha, hp] at hd
    norm_num at hd
  exact ⟨ha0, h2a, h2ab, hne_inv_alg, hne_alg_phys, hne_inv_phys, hnot_alg⟩

/-! ### Three-particle embedding $T^{(3)} = T \otimes \mathbf{1}$ (`qrf.tex:1297-1301`) -/

/-- Action of $T^{(3)} = T \otimes \mathbf{1}$ on three-particle configuration kets
$|g_1, g_2, g_3\rangle$ (`qrf.tex:1297`). -/
theorem toEuclideanLin_tensorMat_angeloT_one_configKet (n : ℕ) [NeZero n]
    (a b g₁ g₂ g₃ : ZMod n) :
    Matrix.toEuclideanLin
        (tensorMat (angeloT n a b) (1 : SystemMat (Multiplicative (ZMod n)) 1))
        (configKet
          ![Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂, Multiplicative.ofAdd g₃]) =
      configKet
        ![Multiplicative.ofAdd (g₁ - 2 * a), Multiplicative.ofAdd (g₂ + 2 * b),
          Multiplicative.ofAdd g₃] := by
  let x : Fin 3 → Multiplicative (ZMod n) :=
    ![Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂, Multiplicative.ofAdd g₃]
  let y : Fin 3 → Multiplicative (ZMod n) :=
    ![Multiplicative.ofAdd (g₁ - 2 * a), Multiplicative.ofAdd (g₂ + 2 * b),
      Multiplicative.ofAdd g₃]
  let x₁ : Fin 2 → Multiplicative (ZMod n) := ![Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂]
  let x₂ : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd g₃
  let y₁ : Fin 2 → Multiplicative (ZMod n) :=
    ![Multiplicative.ofAdd (g₁ - 2 * a), Multiplicative.ofAdd (g₂ + 2 * b)]
  let y₂ : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd g₃
  have hx1 : (splitConfigEquiv (Multiplicative (ZMod n)) 2 1 x).1 = x₁ := by
    refine funext fun i ↦ ?_; rw [splitConfigEquiv_apply]
    rcases fin2_cases i with rfl | rfl <;> rfl
  have hx2 : (splitConfigEquiv (Multiplicative (ZMod n)) 2 1 x).2 = x₂ := by
    refine funext fun i ↦ ?_; rw [splitConfigEquiv_apply]; fin_cases i; rfl
  have hy1 : (splitConfigEquiv (Multiplicative (ZMod n)) 2 1 y).1 = y₁ := by
    refine funext fun i ↦ ?_; rw [splitConfigEquiv_apply]
    rcases fin2_cases i with rfl | rfl <;> rfl
  have hy2 : (splitConfigEquiv (Multiplicative (ZMod n)) 2 1 y).2 = y₂ := by
    refine funext fun i ↦ ?_; rw [splitConfigEquiv_apply]; fin_cases i; rfl
  refine PiLp.ext fun z ↦ ?_
  rw [← mat_entry_eq_toEuclideanLin_configKet, tensorMat_apply, hx1, hx2,
    mat_entry_eq_toEuclideanLin_configKet (angeloT n a b) _ x₁,
    toEuclideanLin_angeloT_configKet_pair, Matrix.one_apply]
  by_cases hz : z = y
  · subst hz
    rw [hy1, hy2, configKet_apply_self, configKet_apply_self,
      ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), mul_one]
  · have hneq : (splitConfigEquiv (Multiplicative (ZMod n)) 2 1 z).1 ≠ y₁ ∨
        (splitConfigEquiv (Multiplicative (ZMod n)) 2 1 z).2 ≠ y₂ := by
      by_contra! hall
      exact hz ((splitConfigEquiv (Multiplicative (ZMod n)) 2 1).injective
        (Prod.ext (hall.1.trans hy1.symm) (hall.2.trans hy2.symm)))
    rw [configKet_apply_of_ne hz]
    rcases hneq with h1 | h2
    · rw [show ![Multiplicative.ofAdd (g₁ - 2 * a), Multiplicative.ofAdd (g₂ + 2 * b)] = y₁
          from rfl, configKet_apply_of_ne h1, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2), mul_zero]

/-- Action of $T^{(3)} = T \otimes \mathbf{1}$ on the three-particle invariant basis state
$|h_1, h_2; \mathbf{1}\rangle$ (`qrf.tex:1299`). -/
theorem toEuclideanLin_tensorMat_angeloT_one_charState (n : ℕ) [NeZero n]
    (a b h₁ h₂ : ZMod n) :
    Matrix.toEuclideanLin
        (tensorMat (angeloT n a b) (1 : SystemMat (Multiplicative (ZMod n)) 1))
        (charState (N := 3) ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] 1) =
      charState (N := 3)
        ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b), Multiplicative.ofAdd (h₂ + 2 * a)] 1 := by
  rw [charState_def, charState_def, map_smul, map_sum]
  congr 1
  rw [(Equiv.sum_comp (Multiplicative.ofAdd (α := ZMod n)) _).symm,
    (Equiv.sum_comp (Multiplicative.ofAdd (α := ZMod n)) _).symm]
  refine (Equiv.sum_comp (Equiv.addRight (2 * a)) _).symm.trans ?_
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Equiv.coe_addRight, MulChar.one_apply (Group.isUnit _),
    MulChar.one_apply (Group.isUnit _), one_smul, one_smul,
    configOfRel_fin3', toEuclideanLin_tensorMat_angeloT_one_configKet, configOfRel_fin3']
  congr 1
  refine funext fun i ↦ ?_
  rcases fin3_cases i with rfl | rfl | rfl <;>
    exact congrArg Multiplicative.ofAdd (by ring)

/-- Factorization $T_{a, b} = U_{-2a}^{\otimes 2}\, T_{0, a+b}$ separating the global translation
by $-2a$ from the relative shift of $2(a + b)$. -/
theorem angeloT_eq_globalTransMat_mul (n : ℕ) [NeZero n] (a b : ZMod n) :
    angeloT n a b =
      globalTransMat (Multiplicative (ZMod n)) 2 (Multiplicative.ofAdd (-2 * a)) *
        angeloT n 0 (a + b) := by
  apply Matrix.toEuclideanLin.injective
  ext ξ x
  have hket : ∀ y : Fin 2 → Multiplicative (ZMod n),
      Matrix.toEuclideanLin (angeloT n a b) (configKet y) =
        Matrix.toEuclideanLin
          (globalTransMat (Multiplicative (ZMod n)) 2 (Multiplicative.ofAdd (-2 * a)) *
            angeloT n 0 (a + b)) (configKet y) := fun y ↦ by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_angeloT_configKet,
      toEuclideanLin_angeloT_configKet, toEuclideanLin_globalTransMat_configKet]
    congr 1; refine funext fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl
    · simp only [Matrix.cons_val_zero]; rw [← ofAdd_add]; congr 1; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← ofAdd_add]; congr 1; ring
  have hξ : Matrix.toEuclideanLin (angeloT n a b) ξ =
      Matrix.toEuclideanLin
        (globalTransMat (Multiplicative (ZMod n)) 2 (Multiplicative.ofAdd (-2 * a)) *
          angeloT n 0 (a + b)) ξ := by
    conv_lhs => rw [← sum_smul_configKet ξ]
    conv_rhs => rw [← sum_smul_configKet ξ]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, map_smul, hket y]
  exact congrArg (fun v : SystemSpace (Multiplicative (ZMod n)) 2 ↦ v x) hξ

/-- Non-uniqueness of the three-particle shift from $T_{\mathrm{inv}}$ alone (`qrf.tex:1301`):
`angeloT n a b` and `angeloT n 0 (a + b)` share the same relational operator
$\hat\Pi_{\mathrm{phys}}$ (and identical $\Pi_{\mathrm{inv}} = \Pi_{\mathrm{alg}} =
\hat\Pi_{\mathrm{phys}} = T_{\mathrm{inv}}$ when $2(a + b) \neq 0$), yet $T^{(3)}$ shifts
$h_2 \mapsto h_2 + 2a$ while `tensorMat (angeloT n 0 (a + b)) 1` leaves $h_2$ fixed; whenever
$2a \neq 0$, their three-particle embeddings and relational compressions differ. -/
theorem angeloT_three_particle_shift_not_determined_by_inv (n : ℕ) [NeZero n] (a b h₁ h₂ : ZMod n) :
    physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) =
      physSuperop (Multiplicative (ZMod n)) 2 (angeloT n 0 (a + b)) ∧
    (2 * (a + b) ≠ 0 →
      invTwirlSym (Multiplicative (ZMod n)) 2 (angeloT n a b) =
        invTwirlSym (Multiplicative (ZMod n)) 2 (angeloT n 0 (a + b)) ∧
      algProj (Multiplicative (ZMod n)) 2 (angeloT n a b) =
        algProj (Multiplicative (ZMod n)) 2 (angeloT n 0 (a + b))) ∧
    Matrix.toEuclideanLin
        (tensorMat (angeloT n a b) (1 : SystemMat (Multiplicative (ZMod n)) 1))
        (charState (N := 3) ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] 1) =
      charState (N := 3)
        ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b), Multiplicative.ofAdd (h₂ + 2 * a)] 1 ∧
    Matrix.toEuclideanLin
        (tensorMat (angeloT n 0 (a + b)) (1 : SystemMat (Multiplicative (ZMod n)) 1))
        (charState (N := 3) ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] 1) =
      charState (N := 3)
        ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b), Multiplicative.ofAdd h₂] 1 ∧
    (2 * a ≠ 0 →
      tensorMat (angeloT n a b) (1 : SystemMat (Multiplicative (ZMod n)) 1) ≠
        tensorMat (angeloT n 0 (a + b)) (1 : SystemMat (Multiplicative (ZMod n)) 1) ∧
      physSuperop (Multiplicative (ZMod n)) 3
          (tensorMat (angeloT n a b) (1 : SystemMat (Multiplicative (ZMod n)) 1)) ≠
        physSuperop (Multiplicative (ZMod n)) 3
          (tensorMat (angeloT n 0 (a + b)) (1 : SystemMat (Multiplicative (ZMod n)) 1))) := by
  classical
  have hphys : physSuperop (Multiplicative (ZMod n)) 2 (angeloT n a b) =
      physSuperop (Multiplicative (ZMod n)) 2 (angeloT n 0 (a + b)) := by
    rw [physSuperop_angeloT, physSuperop_angeloT]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [show h + 2 * 0 + 2 * (a + b) = h + 2 * a + 2 * b by ring]
  have hT1 := toEuclideanLin_tensorMat_angeloT_one_charState n a b h₁ h₂
  have hT2 : Matrix.toEuclideanLin
      (tensorMat (angeloT n 0 (a + b)) (1 : SystemMat (Multiplicative (ZMod n)) 1))
      (charState (N := 3) ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] 1) =
      charState (N := 3)
        ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b), Multiplicative.ofAdd h₂] 1 := by
    rw [toEuclideanLin_tensorMat_angeloT_one_charState,
      show h₁ + 2 * 0 + 2 * (a + b) = h₁ + 2 * a + 2 * b by ring,
      show h₂ + 2 * 0 = h₂ by ring]
  refine ⟨hphys, fun hab ↦ ?_, hT1, hT2, fun h2a ↦ ?_⟩
  · have h2ab : 2 * (0 + (a + b)) ≠ 0 := by simpa using hab
    have hL := invTwirlSym_angeloT_eq_physSuperop hab
    have hR := invTwirlSym_angeloT_eq_physSuperop h2ab
    exact ⟨(hL.1.trans hL.2.1).trans (hphys.trans (hR.1.trans hR.2.1).symm),
      hL.2.1.trans (hphys.trans hR.2.1.symm)⟩
  · have hrel_ne : (![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b),
          Multiplicative.ofAdd (h₂ + 2 * a)] : Fin 2 → Multiplicative (ZMod n)) ≠
        ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b), Multiplicative.ofAdd h₂] := by
      intro hc
      have h1 : h₂ + 2 * a = h₂ := Multiplicative.ofAdd.injective (congrFun hc 1)
      exact h2a (by linear_combination h1)
    have hstate_ne :
        charState (N := 3)
            ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b), Multiplicative.ofAdd (h₂ + 2 * a)] 1 ≠
          charState (N := 3)
            ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b), Multiplicative.ofAdd h₂] 1 := by
      intro hc
      have hin := congrArg (fun v ↦
        ⟪charState (N := 3)
          ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b), Multiplicative.ofAdd (h₂ + 2 * a)] 1,
          v⟫_ℂ) hc
      rw [inner_charState_self, inner_charState_of_ne (Or.inl hrel_ne)] at hin
      exact one_ne_zero hin
    refine ⟨fun hc ↦ hstate_ne ?_, fun hc ↦ hstate_ne ?_⟩
    · rw [← hT1, ← hT2, hc]
    · have hc' := congrArg (fun M ↦ Matrix.toEuclideanLin M
          (charState (N := 3) ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] 1)) hc
      have hp1 : Matrix.toEuclideanLin (physSuperop (Multiplicative (ZMod n)) 3
            (tensorMat (angeloT n a b) (1 : SystemMat (Multiplicative (ZMod n)) 1)))
          (charState (N := 3) ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] 1) =
          charState (N := 3) ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b),
            Multiplicative.ofAdd (h₂ + 2 * a)] 1 := by
        rw [physSuperop_eq_physProj_conj, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          toEuclideanLin_physProj_charState,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hT1,
          toEuclideanLin_physProj_charState, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hp2 : Matrix.toEuclideanLin (physSuperop (Multiplicative (ZMod n)) 3
            (tensorMat (angeloT n 0 (a + b)) (1 : SystemMat (Multiplicative (ZMod n)) 1)))
          (charState (N := 3) ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] 1) =
          charState (N := 3) ![Multiplicative.ofAdd (h₁ + 2 * a + 2 * b),
            Multiplicative.ofAdd h₂] 1 := by
        rw [physSuperop_eq_physProj_conj, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          toEuclideanLin_physProj_charState,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hT2,
          toEuclideanLin_physProj_charState, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rwa [hp1, hp2] at hc'

end Papers.arxiv_2011_01951
