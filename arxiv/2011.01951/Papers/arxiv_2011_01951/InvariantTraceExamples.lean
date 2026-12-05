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

public import Mathlib.Data.ZMod.ValMinAbs
public import Papers.arxiv_2011_01951.InvariantTraces
public import Papers.arxiv_2011_01951.OperationalExamples
public import Papers.arxiv_2011_01951.ParadoxStates

/-!
# Invariant Traces Applied to the Paradox of the Third Particle

Formalizes Subsection 4.2 (`SubsecClassTraces`, `qrf.tex:1069-1105`) of `arXiv:2011.01951`
(*Quantum* 5, 530 (2021))
under standard Lean axioms:

1. Symmetry invariance of $\mathrm{Trinv}_3^U$ on $|\Psi\rangle$ and $|\Psi'\rangle$
   (`qrf.tex:1071`).
2. Particle-1 invariant trace $\mathrm{Trinv}_3^{\mathbf{1}}|\Psi\rangle\langle\Psi|$ erasing
   $\theta$ under the sharp hypothesis $2a \neq 0$ (`qrf.tex:1075-1083`), plus a sharpness
   counterexample at `n = 4, a = 2, b = 1, c = 0` where $a \neq 0, 2(a + b) \neq 0, 2a = 0$.
3. Action on $\Pi_{\mathbf{h};\chi\neq\mathbf{1}}$ (`qrf.tex:1087`) and center-of-mass action on
   $|\mathbf{l};\mathbf{1}\rangle\langle\mathbf{p};\mathbf{1}|$ (`qrf.tex:1093`).
4. Unsigned-representative counterexample (`n = 5, a = 1, b = 1, c = 0, m = ![1, 1]`) under `[0, n)`
   representatives (`ZMod.val`) and sharp repair `centerOfMassBalancedSymmetry` using balanced
   representatives `ZMod.valMinAbs` (`qrf.tex:1098-1103`).

## Main declarations

* `Papers.arxiv_2011_01951.invTrace_ketBra_paradoxPsi3_eq_aligned`,
  `Papers.arxiv_2011_01951.invTrace_one_ketBra_paradoxPsi3`,
  `Papers.arxiv_2011_01951.invTrace_one_ketBra_paradoxPsi3_eq_partialTraceLast`,
  `Papers.arxiv_2011_01951.obsEquiv_invTrace_one_ketBra_paradoxPsi3`,
  `Papers.arxiv_2011_01951.invTrace_one_ketBra_paradoxPsi3_eq_zero`,
  `Papers.arxiv_2011_01951.invTrace_one_ketBra_paradoxPsi3_two_mul_a_eq_zero_counterexample`:
  symmetry invariance and particle-1 invariant trace.
* `Papers.arxiv_2011_01951.invTrace_nonTrivSectorProj`,
  `Papers.arxiv_2011_01951.invTrace_centerOfMassSymmetry_ketBra_charState`,
  `Papers.arxiv_2011_01951.invTrace_centerOfMassSymmetry_counterexample`: sector action, CoM
  action, and unsigned-representative counterexample.
* `Papers.arxiv_2011_01951.centerOfMassBalancedShift`,
  `Papers.arxiv_2011_01951.centerOfMassBalancedSymmetry`,
  `Papers.arxiv_2011_01951.invTrace_centerOfMassBalancedSymmetry_ketBra_charState`,
  `Papers.arxiv_2011_01951.invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3`,
  `Papers.arxiv_2011_01951.obsEquiv_invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3`,
  `Papers.arxiv_2011_01951.pureSymEquiv_of_obsEquiv_invTrace_centerOfMassBalancedSymmetry`,
  `Papers.arxiv_2011_01951.invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3_zero_ne_pi`:
  balanced-representative repair.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:1069-1105`, Subsection 4.2
  `SubsecClassTraces`).

## Formalization notes

* Under `[0, n)` representatives `ZMod.val` in `centerOfMassShift`, `qrf.tex:1098` fails (`n = 5,
  a = 1, b = 1, c = 0, m = ![1, 1]` erases $\theta$); replacing `ZMod.val` with `ZMod.valMinAbs`
  (`centerOfMassBalancedSymmetry`) gives the sharp repair for $a + b \neq 0$ and $2|a + b| < n$.
* Erasing $\theta$ in `qrf.tex:1075-1083` requires $2a \neq 0$ in $\mathbb{Z}_n$ rather than
  $a \neq 0$ (`qrf.tex:869`): at `n = 4, a = 2, b = 1, c = 0`, $a \neq 0$ and $2(a + b) \neq 0$
  hold, yet $2a = 0$ causes $\theta$ to survive.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### Private helpers -/

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl) | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma inv_sqrt2_norm_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hr : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [hr, ← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)

private lemma sum_pair_fun {α M : Type*} [Fintype α] [AddCommMonoid M]
    {x y : α} (hxy : x ≠ y) (f : α → M) (hf : ∀ z, z ≠ x → z ≠ y → f z = 0) :
    ∑ z : α, f z = f x + f y := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase (Finset.univ.erase x) _
      (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩), Finset.sum_eq_zero, add_zero]
  exact fun z hz ↦ hf z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    (Finset.mem_erase.mp hz).1

private lemma configOfRel_fin2 (n : ℕ) (g h : ZMod n) :
    configOfRel (N := 2) (Multiplicative.ofAdd g) (fun _ : Fin 1 ↦ Multiplicative.ofAdd h) =
      ![Multiplicative.ofAdd g, Multiplicative.ofAdd (h + g)] := by
  refine funext fun i ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · simp
  · rw [show (1 : Fin 2) = ⟨(0 : Fin 1).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ, ← ofAdd_add]; rfl

private lemma configOfRel_fin3 (n : ℕ) (g h₁ h₂ : ZMod n) :
    configOfRel (N := 3) (Multiplicative.ofAdd g)
        ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] =
      ![Multiplicative.ofAdd g, Multiplicative.ofAdd (h₁ + g),
        Multiplicative.ofAdd (h₂ + g)] := by
  refine funext fun i ↦ ?_
  rcases fin3_cases i with rfl | rfl | rfl
  · simp
  · rw [show (1 : Fin 3) = ⟨(0 : Fin 2).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ]; simp [← ofAdd_add]
  · rw [show (2 : Fin 3) = ⟨(1 : Fin 2).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ]; simp [← ofAdd_add]

private lemma eq_appendRel_fin2 {G : Type*} (k : Fin 2 → G) :
    k = appendRel (fun _ : Fin 1 ↦ k 0) (fun _ : Fin 1 ↦ k 1) := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp [appendRel_apply]

private lemma neg_eq_self_iff_two_mul {n : ℕ} (x : ZMod n) : -x = x ↔ 2 * x = 0 :=
  ⟨fun h ↦ by calc 2 * x = x + x := two_mul x
    _ = -x + x := by nth_rw 1 [← h]
    _ = 0 := neg_add_cancel x,
   fun h ↦ neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using h)⟩

private lemma paradoxRel3_ne_iff (n : ℕ) (a b c : ZMod n) :
    (![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)] :
        Fin 2 → Multiplicative (ZMod n)) ≠
      ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)] ↔
      2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.apply_eq_iff_eq, not_and]
  have h1 : (a + b = -(a + b)) ↔ 2 * (a + b) = 0 := by rw [eq_comm, neg_eq_self_iff_two_mul]
  have h2 : (a + c = -a + c) ↔ 2 * a = 0 := by
    rw [← neg_eq_self_iff_two_mul a, eq_comm]; exact add_left_inj c
  rw [h1, h2]; tauto

private lemma pureSymEquiv_trans {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ₁ ψ₂ ψ₃ : SystemSpace G N}
    (h₁₂ : PureSymEquiv ψ₁ ψ₂) (h₂₃ : PureSymEquiv ψ₂ ψ₃) : PureSymEquiv ψ₁ ψ₃ := by
  rcases (pureSymEquiv_def ψ₁ ψ₂).mp h₁₂ with ⟨U₁, hU₁, rfl⟩
  rcases (pureSymEquiv_def _ ψ₃).mp h₂₃ with ⟨U₂, hU₂, rfl⟩
  rcases (isPhaseSymmetry_def U₁).mp hU₁ with ⟨V₁, hV₁, θ₁, rfl⟩
  rcases (isPhaseSymmetry_def U₂).mp hU₂ with ⟨V₂, hV₂, θ₂, rfl⟩
  obtain ⟨f₁, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hV₁
  obtain ⟨f₂, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hV₂
  refine (pureSymEquiv_def _ _).mpr
    ⟨Complex.exp (((θ₂ + θ₁ : ℝ) : ℂ) * Complex.I) • condTransMat (f₂ * f₁),
      (isPhaseSymmetry_def _).mpr
        ⟨condTransMat (f₂ * f₁), isGSystemSymmetry_condTransMat _, θ₂ + θ₁, rfl⟩, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← Complex.exp_add, condTransMat_mul,
    toEuclideanLin_mul_apply]
  push_cast; ring_nf

private lemma invTwirlSym_ketBra_configOfRel_diag {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (g : G) (h : Fin (N - 1) → G) :
    invTwirlSym G N (ketBra (configKet (configOfRel g h)) (configKet (configOfRel g h))) =
      ((Fintype.card G : ℂ)⁻¹) • ketBra (charState h 1) (charState h 1) +
        ((Fintype.card G : ℂ)⁻¹) • nonTrivSectorProj h := by
  classical
  let α : (Fin (N - 1) → G) → ℂ := fun k ↦ if k = h then 1 else 0
  have hdecomp : configKet (configOfRel g h) =
      ∑ k : Fin (N - 1) → G, α k • configKet (configOfRel ((fun _ ↦ g) k) k) := by simp [α]
  rw [invTwirlSym_ketBra_sector_sum hdecomp, Finset.sum_eq_single h, Finset.sum_eq_single h,
    Finset.sum_eq_single h]
  · simp [α, div_eq_mul_inv]
  · intro k _ hk; simp [α, hk]
  · simp
  · intro j _ hj; simp [α, hj]
  · simp
  · intro k _ hk; simp [α, hk]
  · simp

private lemma invTwirlSym_ketBra_paradoxPsi3 {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0) (c : ZMod n) (θ : ℝ) :
    let l : Fin 2 → Multiplicative (ZMod n) :=
      ![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)]
    let p : Fin 2 → Multiplicative (ZMod n) :=
      ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)]
    invTwirlSym (Multiplicative (ZMod n)) 3
        (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      ((2 * (n : ℂ))⁻¹) • ketBra (charState (N := 3) l 1) (charState (N := 3) l 1) +
      (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ))) •
        ketBra (charState (N := 3) l 1) (charState (N := 3) p 1) +
      (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ))) •
        ketBra (charState (N := 3) p 1) (charState (N := 3) l 1) +
      ((2 * (n : ℂ))⁻¹) • ketBra (charState (N := 3) p 1) (charState (N := 3) p 1) +
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj (N := 3) l +
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj (N := 3) p := by
  intro l p
  have hne : l ≠ p := (paradoxRel3_ne_iff n a b c).mpr hab
  let g : (Fin 2 → Multiplicative (ZMod n)) → Multiplicative (ZMod n) :=
    fun k ↦ if k = l then Multiplicative.ofAdd (-a)
      else if k = p then Multiplicative.ofAdd a else 1
  let α : (Fin 2 → Multiplicative (ZMod n)) → ℂ :=
    fun k ↦ if k = l then (Real.sqrt 2 : ℂ)⁻¹
      else if k = p then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) else 0
  have hdecomp : paradoxPsi3 n a b c θ =
      ∑ k : Fin 2 → Multiplicative (ZMod n),
        α k • configKet (configOfRel (N := 3) (g k) k) := by
    have hc1 : configOfRel (N := 3) (g l) l =
        ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b, Multiplicative.ofAdd c] := by
      rw [show g l = Multiplicative.ofAdd (-a) by simp [g], configOfRel_fin3]
      exact funext fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> simp [add_neg_cancel_comm]
    have hc2 : configOfRel (N := 3) (g p) p =
        ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b), Multiplicative.ofAdd c] := by
      rw [show g p = Multiplicative.ofAdd a by simp [g, hne.symm], configOfRel_fin3]
      exact funext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp
    rw [sum_pair_fun hne _ (fun k hkl hkp ↦ by simp [α, hkl, hkp]),
      show α l = (Real.sqrt 2 : ℂ)⁻¹ by simp [α],
      show α p = (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) by simp [α, hne.symm],
      hc1, hc2, paradoxPsi3_def, smul_add, smul_smul]
  rw [invTwirlSym_ketBra_sector_sum hdecomp]
  simp only [Fintype.card_multiplicative, ZMod.card]
  have hin (k : Fin 2 → Multiplicative (ZMod n)) :
      ∑ q, (α k * star (α q) / (n : ℂ)) •
          ketBra (charState (N := 3) k 1) (charState (N := 3) q 1) =
        (α k * star (α l) / (n : ℂ)) •
          ketBra (charState (N := 3) k 1) (charState (N := 3) l 1) +
        (α k * star (α p) / (n : ℂ)) •
          ketBra (charState (N := 3) k 1) (charState (N := 3) p 1) :=
    sum_pair_fun hne _ fun q hql hqp ↦ by simp [α, hql, hqp]
  simp_rw [hin]
  rw [sum_pair_fun hne _ (fun k hkl hkp ↦ by simp [α, hkl, hkp]),
    sum_pair_fun hne _ (fun k hkl hkp ↦ by simp [α, hkl, hkp])]
  have hr : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hst : star (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  have hee : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    simpa [hr] using inv_sqrt2_norm_sq
  have h_ll : α l * star (α l) / (n : ℂ) = (2 * (n : ℂ))⁻¹ := by
    simp only [α, ite_true, hr]; rw [hsq]; ring
  have h_lp : α l * star (α p) / (n : ℂ) =
      Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ)) := by
    simp only [α, hne.symm, ite_true, ite_false, star_mul', hr, hst]
    rw [← mul_assoc, hsq]; ring
  have h_pl : α p * star (α l) / (n : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ)) := by
    simp only [α, hne.symm, ite_true, ite_false, hr]
    rw [mul_right_comm, hsq]; ring
  have h_pp : α p * star (α p) / (n : ℂ) = (2 * (n : ℂ))⁻¹ := by
    simp only [α, hne.symm, ite_true, ite_false, star_mul', hr, hst]
    rw [mul_mul_mul_comm, hsq, hee, mul_one]; ring
  have h_nl : ((‖α l‖ ^ 2 : ℝ) / (n : ℂ)) = (2 * (n : ℂ))⁻¹ := by
    simp only [α, ite_true, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; ring
  have h_np : ((‖α p‖ ^ 2 : ℝ) / (n : ℂ)) = (2 * (n : ℂ))⁻¹ := by
    simp only [α, hne.symm, ite_true, ite_false, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; ring
  rw [h_ll, h_lp, h_pl, h_pp, h_nl, h_np]; abel

private lemma invTrace_ketBra_charState_of_eq_condTransMat {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {U : SystemMat G 2} (hU : IsGSystemSymmetry U)
    {f : (Fin 1 → G) → G} (hf : U = condTransMat f) (l p : Fin 2 → G) :
    invTrace 1 U hU (ketBra (charState (N := 3) l 1) (charState (N := 3) p 1)) =
      if f (fun _ ↦ l 0) * l 1 = f (fun _ ↦ p 0) * p 1 then
        ketBra (charState (N := 2) (fun _ : Fin 1 ↦ l 0) 1)
          (charState (N := 2) (fun _ : Fin 1 ↦ p 0) 1)
      else 0 := by
  classical
  have hsym := symCondFun_eq_of_condTransMat hU hf
  rw [invTrace_eq_sum]
  have hnt : ∑ h : Fin 1 → G, (∑ g : Fin 1 → G,
      (nonTrivSectorProj (N := 3) (appendRel h g) *
        ketBra (charState (N := 3) l 1) (charState (N := 3) p 1)).trace /
        ((Fintype.card G : ℂ) - 1)) • nonTrivSectorProj (N := 2) h = 0 :=
    Finset.sum_eq_zero fun h _ ↦ by
      rw [Finset.sum_eq_zero fun g _ ↦ by
        rw [nonTrivSectorProj_mul_eq_zero_of_mem_physSubalgebra (N := 3)
          (ketBra_charState_mem_physSubalgebra (N := 3) l p) (appendRel h g),
          Matrix.trace_zero, zero_div], zero_smul]
  rw [hnt, add_zero]
  have heq_append (h g : Fin 1 → G) (k : Fin 2 → G) :
      appendRel h (fun m ↦ (f h)⁻¹ * g m) = k ↔
        h = (fun _ : Fin 1 ↦ k 0) ∧ g = (fun _ : Fin 1 ↦ f (fun _ : Fin 1 ↦ k 0) * k 1) := by
    conv_lhs => rw [eq_appendRel_fin2 k]
    rw [appendRel_eq_iff]
    constructor
    · rintro ⟨rfl, hg⟩
      exact ⟨rfl, funext fun m ↦ eq_mul_of_inv_mul_eq (congrFun hg m)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, funext fun _ ↦ by simp⟩
  have hinner (h j : Fin 1 → G) : (∑ g : Fin 1 → G,
      ⟪charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1,
        Matrix.toEuclideanLin (ketBra (charState (N := 3) l 1) (charState (N := 3) p 1))
          (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)⟫_ℂ) =
      if h = (fun _ : Fin 1 ↦ l 0) ∧ j = (fun _ : Fin 1 ↦ p 0) ∧
          f (fun _ ↦ l 0) * l 1 = f (fun _ ↦ p 0) * p 1 then 1 else 0 := by
    simp only [hsym, toEuclideanLin_ketBra, inner_smul_right]
    by_cases hc : h = (fun _ : Fin 1 ↦ l 0) ∧ j = (fun _ : Fin 1 ↦ p 0)
    · rcases hc with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ f (fun _ ↦ l 0) * l 1)]
      · rw [(heq_append _ (fun _ ↦ f (fun _ ↦ l 0) * l 1) l).mpr ⟨rfl, rfl⟩,
          inner_charState_self, mul_one]
        by_cases hcond : f (fun _ ↦ l 0) * l 1 = f (fun _ ↦ p 0) * p 1
        · rw [(heq_append _ (fun _ ↦ f (fun _ ↦ l 0) * l 1) p).mpr
              ⟨rfl, funext fun _ ↦ hcond⟩, inner_charState_self]
          exact (ite_eq_left_iff.mpr fun h' ↦ absurd ⟨rfl, rfl, hcond⟩ h').symm
        · have ha2 : appendRel (fun _ : Fin 1 ↦ p 0)
              (fun m ↦ (f (fun _ ↦ p 0))⁻¹ * ((fun _ : Fin 1 ↦ f (fun _ ↦ l 0) * l 1) m)) ≠
              p := fun hq ↦
            hcond (congrFun ((heq_append _ (fun _ ↦ f (fun _ ↦ l 0) * l 1) p).mp hq).2 0)
          rw [inner_charState_of_ne (N := 3) (Or.inl ha2.symm)]
          exact (ite_eq_right_iff.mpr fun h' ↦ absurd h'.2.2 hcond).symm
      · intro g _ hg
        have ha1 : appendRel (fun _ : Fin 1 ↦ l 0)
            (fun m ↦ (f (fun _ ↦ l 0))⁻¹ * g m) ≠ l := fun hq ↦ hg ((heq_append _ g l).mp hq).2
        rw [inner_charState_of_ne (N := 3) (Or.inl ha1), mul_zero]
      · simp
    · have hz : (0 : ℂ) = if h = (fun _ : Fin 1 ↦ l 0) ∧ j = (fun _ : Fin 1 ↦ p 0) ∧
          f (fun _ ↦ l 0) * l 1 = f (fun _ ↦ p 0) * p 1 then 1 else 0 :=
        (ite_eq_right_iff.mpr fun h' ↦ absurd ⟨h'.1, h'.2.1⟩ hc).symm
      rw [← hz]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      rcases not_and_or.mp hc with hh | hj
      · have ha1 : appendRel h (fun m ↦ (f h)⁻¹ * g m) ≠ l :=
          fun hq ↦ hh ((heq_append h g l).mp hq).1
        rw [inner_charState_of_ne (N := 3) (Or.inl ha1), mul_zero]
      · have ha2 : appendRel j (fun m ↦ (f j)⁻¹ * g m) ≠ p :=
          fun hq ↦ hj ((heq_append j g p).mp hq).1
        rw [inner_charState_of_ne (N := 3) (Or.inl ha2.symm), zero_mul]
  simp_rw [hinner]
  by_cases hcond : f (fun _ ↦ l 0) * l 1 = f (fun _ ↦ p 0) * p 1
  · rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ l 0)]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ p 0)]
      · simp [hcond]
      · intro j _ hj; simp [hj]
      · simp
    · intro h _ hh; exact Finset.sum_eq_zero fun j _ ↦ by simp [hh]
    · simp
  · simp [hcond]

/-- Action of `invTrace 1 U hU` on $\Pi_{\mathbf{h};\chi\neq\mathbf{1}}$ (`qrf.tex:1087`). -/
theorem invTrace_nonTrivSectorProj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (U : SystemMat G 2) (hU : IsGSystemSymmetry U) (h : Fin 2 → G) :
    invTrace 1 U hU (nonTrivSectorProj h) = nonTrivSectorProj (fun _ : Fin 1 ↦ h 0) := by
  classical
  rw [invTrace_eq_sum]
  have hp : ∑ h' : Fin 1 → G, ∑ j' : Fin 1 → G, (∑ g : Fin 1 → G,
      ⟪charState (appendRel h' (fun m ↦ (symCondFun hU h')⁻¹ * g m)) 1,
        Matrix.toEuclideanLin (nonTrivSectorProj h)
          (charState (appendRel j' (fun m ↦ (symCondFun hU j')⁻¹ * g m)) 1)⟫_ℂ) •
      ketBra (charState (N := 2) h' 1) (charState (N := 2) j' 1) = 0 :=
    Finset.sum_eq_zero fun h' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
      rw [Finset.sum_eq_zero fun g _ ↦ by rw [toEuclideanLin_nonTrivSectorProj_charState]; simp,
        zero_smul]
  rw [hp, zero_add]
  by_cases hG : Fintype.card G ≤ 1
  · simp [nonTrivSectorProj_eq_zero_of_card_le_one hG]
  · have hne := card_sub_one_ne_zero hG
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ h 0)]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ h 1)]
      · rw [← eq_appendRel_fin2 h, trace_nonTrivSectorProj_mul,
          ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), div_self hne, one_smul]
      · intro g _ hg
        rw [eq_appendRel_fin2 h, trace_nonTrivSectorProj_mul,
          ite_eq_right_iff.mpr (fun hc ↦ absurd (appendRel_eq_iff.mp hc).2 hg), zero_div]
      · simp
    · intro h' _ hh'
      rw [Finset.sum_eq_zero fun g _ ↦ by
        rw [eq_appendRel_fin2 h, trace_nonTrivSectorProj_mul,
          ite_eq_right_iff.mpr (fun hc ↦ absurd (appendRel_eq_iff.mp hc).1 hh'), zero_div],
        zero_smul]
    · simp

private lemma invTrace_condTransMat_ketBra_paradoxPsi3 {n : ℕ} [NeZero n] (a b : ZMod n)
    (hab : 2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0) (c : ZMod n) (θ : ℝ)
    {f : (Fin 1 → Multiplicative (ZMod n)) → Multiplicative (ZMod n)}
    {U : SystemMat (Multiplicative (ZMod n)) 2} (hU : IsGSystemSymmetry U)
    (hf : U = condTransMat f) :
    let h : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    invTrace 1 U hU (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      ((2 * (n : ℂ))⁻¹) • ketBra (charState h 1) (charState h 1) +
      ((2 * (n : ℂ))⁻¹) • ketBra (charState j 1) (charState j 1) +
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj h +
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj j +
      if f h * Multiplicative.ofAdd (a + c) = f j * Multiplicative.ofAdd (-a + c) then
        (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ))) •
          ketBra (charState h 1) (charState j 1) +
        (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ))) •
          ketBra (charState j 1) (charState h 1)
      else 0 := by
  classical
  intro h j
  have hobs : ObsEquiv (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ))
      (invTwirlSym (Multiplicative (ZMod n)) 3
        (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ))) :=
    obsEquiv_iff_invTwirlSym_eq.mpr (invTwirlSym_idem _).symm
  rw [invTrace_eq_of_obsEquiv 1 U hU hobs, invTwirlSym_ketBra_paradoxPsi3 hab c θ]
  simp only [map_add, map_smul, invTrace_ketBra_charState_of_eq_condTransMat hU hf,
    invTrace_nonTrivSectorProj, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]
  dsimp only [h, j]
  by_cases heq :
      f (fun _ ↦ Multiplicative.ofAdd (a + b)) * Multiplicative.ofAdd (a + c) =
        f (fun _ ↦ Multiplicative.ofAdd (-(a + b))) * Multiplicative.ofAdd (-a + c)
  · simp only [iff_true_intro heq, iff_true_intro heq.symm, ite_true]; abel
  · simp only [iff_false_intro heq, iff_false_intro (Ne.symm heq), ite_false, smul_zero, add_zero]

private lemma inner_charState_one_invTwirlSym_ketBra_paradoxPsi2 {n : ℕ} [NeZero n]
    {a b : ZMod n} (hab : 2 * (a + b) ≠ 0) (θ : ℝ) :
    let h : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    ⟪charState (N := 2) h 1,
      Matrix.toEuclideanLin
        (invTwirlSym (Multiplicative (ZMod n)) 2
          (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)))
        (charState (N := 2) j 1)⟫_ℂ =
      Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ)) := by
  classical
  intro h j
  have hhj : h ≠ j := fun hc ↦ hab ((neg_eq_self_iff_two_mul (a + b)).mp
    (Multiplicative.ofAdd.injective (congrFun hc 0)).symm)
  have h0 : ⟪charState (N := 2) h 1, charState (N := 2) j 1⟫_ℂ = 0 :=
    inner_charState_of_ne (N := 2) (Or.inl hhj)
  have hnt (k : Fin 1 → Multiplicative (ZMod n)) :
      Matrix.toEuclideanLin (nonTrivSectorProj (N := 2) k) (charState (N := 2) j 1) = 0 := by
    rw [toEuclideanLin_nonTrivSectorProj_charState]; simp
  rw [invTwirlSym_ketBra_paradoxPsi2 hab θ]
  dsimp only [h, j] at h0 hnt ⊢
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, toEuclideanLin_ketBra, hnt, h0, inner_charState_self,
    smul_zero, zero_smul, mul_zero, mul_one, add_zero, zero_add]

private lemma inner_charState_one_incohMix {n : ℕ} [NeZero n]
    {h j : Fin 1 → Multiplicative (ZMod n)} (hhj : h ≠ j) :
    ⟪charState (N := 2) h 1,
      Matrix.toEuclideanLin
        (((2 * (n : ℂ))⁻¹) • ketBra (charState h 1) (charState h 1) +
          ((2 * (n : ℂ))⁻¹) • ketBra (charState j 1) (charState j 1) +
          ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj h +
          ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj j)
        (charState (N := 2) j 1)⟫_ℂ = 0 := by
  classical
  have h0 : ⟪charState (N := 2) h 1, charState (N := 2) j 1⟫_ℂ = 0 :=
    inner_charState_of_ne (N := 2) (Or.inl hhj)
  have hnt (k : Fin 1 → Multiplicative (ZMod n)) :
      Matrix.toEuclideanLin (nonTrivSectorProj (N := 2) k) (charState (N := 2) j 1) = 0 := by
    rw [toEuclideanLin_nonTrivSectorProj_charState]; simp
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, toEuclideanLin_ketBra, hnt, h0, inner_charState_self,
    smul_zero, inner_zero_right, zero_smul, mul_zero, add_zero]

private lemma invTwirlSym_ketBra_paradoxPsi2_zero_ne_pi {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * (a + b) ≠ 0) :
    invTwirlSym (Multiplicative (ZMod n)) 2
        (ketBra (paradoxPsi2 n a b 0) (paradoxPsi2 n a b 0)) ≠
      invTwirlSym (Multiplicative (ZMod n)) 2
        (ketBra (paradoxPsi2 n a b Real.pi) (paradoxPsi2 n a b Real.pi)) := by
  let h : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (a + b)
  let j : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
  intro hc
  have hent := congrArg (fun M ↦
    ⟪charState (N := 2) h 1, Matrix.toEuclideanLin M (charState (N := 2) j 1)⟫_ℂ) hc
  rw [inner_charState_one_invTwirlSym_ketBra_paradoxPsi2 hab 0,
    inner_charState_one_invTwirlSym_ketBra_paradoxPsi2 hab Real.pi] at hent
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, Complex.exp_neg,
    Complex.exp_pi_mul_I] at hent
  have hne0 : (2 * (n : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne n)))
  have h1 : (1 : ℂ) * (2 * (n : ℂ))⁻¹ = (-1 : ℂ) * (2 * (n : ℂ))⁻¹ := by
    simpa [div_eq_mul_inv] using hent
  norm_num at h1; exact hne0 (by linear_combination h1 / 2)

/-! ### Symmetry invariance and particle-1 invariant trace (`qrf.tex:1071-1083`) -/

/-- Symmetry invariance of $\mathrm{Trinv}_3^U$ on $|\Psi\rangle$ and $|\Psi'\rangle$
(`qrf.tex:1071`). -/
theorem invTrace_ketBra_paradoxPsi3_eq_aligned {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0) (c : ZMod n) (θ : ℝ)
    (U : SystemMat (Multiplicative (ZMod n)) 2) (hU : IsGSystemSymmetry U) :
    invTrace 1 U hU (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      invTrace 1 U hU (ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ)) := by
  have h1 := isAlignable_paradoxPsi3 hab c θ
  obtain ⟨hpe, hal⟩ := pureSymEquiv_paradoxPsi3_paradoxPsi3Aligned hab c θ
  exact invTrace_eq_of_obsEquiv 1 U hU ((pureSymEquiv_iff_obsEquiv_of_isAlignable h1
    (forall_isAlignable_alignSubspace 0 _ hal)).mp hpe)

/-- Particle-1 invariant trace $\mathrm{Trinv}_3^{\mathbf{1}}|\Psi\rangle\langle\Psi|$
under the sharp hypothesis $2a \neq 0$ (`qrf.tex:1075-1083`). -/
theorem invTrace_one_ketBra_paradoxPsi3 {n : ℕ} [NeZero n] {a : ZMod n} (ha : 2 * a ≠ 0)
    (b c : ZMod n) (θ : ℝ) :
    let h : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    invTrace 1 (1 : SystemMat (Multiplicative (ZMod n)) 2) (isGSystemSymmetry_one _ 2)
        (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      ((2 * (n : ℂ))⁻¹) • ketBra (charState h 1) (charState h 1) +
      ((2 * (n : ℂ))⁻¹) • ketBra (charState j 1) (charState j 1) +
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj h +
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj j ∧
    invTrace 1 (1 : SystemMat (Multiplicative (ZMod n)) 2) (isGSystemSymmetry_one _ 2)
        (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      invTwirlSym (Multiplicative (ZMod n)) 2
        (((2 : ℂ)⁻¹) •
          (ketBra (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)])
              (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)]) +
            ketBra (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))])
              (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))]))) := by
  intro h j
  have hne : (1 : (Fin 1 → Multiplicative (ZMod n)) → Multiplicative (ZMod n)) h *
      Multiplicative.ofAdd (a + c) ≠
      (1 : (Fin 1 → Multiplicative (ZMod n)) → Multiplicative (ZMod n)) j *
      Multiplicative.ofAdd (-a + c) := fun hc ↦ by
    simp only [Pi.one_apply, one_mul, Equiv.apply_eq_iff_eq] at hc
    exact ha ((neg_eq_self_iff_two_mul a).mp (add_right_cancel hc).symm)
  have hlhs := invTrace_condTransMat_ketBra_paradoxPsi3 a b (Or.inr ha) c θ
    (isGSystemSymmetry_one _ 2) condTransMat_one.symm
  dsimp only at hlhs
  split_ifs at hlhs with hc
  · exact absurd hc hne
  · rw [add_zero] at hlhs
    refine ⟨hlhs, ?_⟩
    have h2h : ![Multiplicative.ofAdd (0 : ZMod n), Multiplicative.ofAdd (a + b)] =
        configOfRel (N := 2) 1 h := by
      rw [show (1 : Multiplicative (ZMod n)) = Multiplicative.ofAdd 0 from rfl, configOfRel_fin2]
      simp
    have h2j : ![Multiplicative.ofAdd (0 : ZMod n), Multiplicative.ofAdd (-(a + b))] =
        configOfRel (N := 2) 1 j := by
      rw [show (1 : Multiplicative (ZMod n)) = Multiplicative.ofAdd 0 from rfl, configOfRel_fin2]
      simp
    rw [hlhs, h2h, h2j, LinearMap.map_smul, LinearMap.map_add,
      invTwirlSym_ketBra_configOfRel_diag, invTwirlSym_ketBra_configOfRel_diag]
    simp only [Fintype.card_multiplicative, ZMod.card, smul_add, smul_smul]
    rw [show (2 : ℂ)⁻¹ * (n : ℂ)⁻¹ = (2 * (n : ℂ))⁻¹ by rw [← mul_inv]]
    abel

/-- Equality of $\mathrm{Trinv}_3^{\mathbf{1}}|\Psi\rangle\langle\Psi|$ with the twirled
particle-1 partial trace of $|\Psi'\rangle$ when $2a \neq 0$ (`qrf.tex:1083`). -/
theorem invTrace_one_ketBra_paradoxPsi3_eq_partialTraceLast {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : 2 * a ≠ 0) (b c : ZMod n) (θ : ℝ) :
    invTrace 1 (1 : SystemMat (Multiplicative (ZMod n)) 2) (isGSystemSymmetry_one _ 2)
        (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      invTwirlSym (Multiplicative (ZMod n)) 2
        (partialTraceLast (Multiplicative (ZMod n)) 2 1
          (ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ))) := by
  rw [(invTrace_one_ketBra_paradoxPsi3 ha b c θ).2,
    partialTraceLast_ketBra_paradoxPsi3Aligned ha b c θ]

/-- Observational equivalence of $\mathrm{Trinv}_3^{\mathbf{1}}|\Psi\rangle\langle\Psi|$ with
$|0\rangle\langle 0|_1 \otimes \frac{1}{2}(|a+b\rangle\langle a+b| +
|-a-b\rangle\langle -a-b|)_2$ when $2a \neq 0$ (`qrf.tex:1081`). -/
theorem obsEquiv_invTrace_one_ketBra_paradoxPsi3 {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : 2 * a ≠ 0) (b c : ZMod n) (θ : ℝ) :
    ObsEquiv
      (invTrace 1 (1 : SystemMat (Multiplicative (ZMod n)) 2) (isGSystemSymmetry_one _ 2)
        (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)))
      (((2 : ℂ)⁻¹) •
        (ketBra (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)])
            (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)]) +
          ketBra (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))])
            (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))]))) := by
  rw [(invTrace_one_ketBra_paradoxPsi3 ha b c θ).2, obsEquiv_iff_invTwirlSym_eq, invTwirlSym_idem]

/-- Phase independence of $\mathrm{Trinv}_3^{\mathbf{1}}|\Psi\rangle\langle\Psi|$ when
$2a \neq 0$ (`qrf.tex:1083`). -/
theorem invTrace_one_ketBra_paradoxPsi3_eq_zero {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : 2 * a ≠ 0) (b c : ZMod n) (θ : ℝ) :
    invTrace 1 (1 : SystemMat (Multiplicative (ZMod n)) 2) (isGSystemSymmetry_one _ 2)
        (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      invTrace 1 (1 : SystemMat (Multiplicative (ZMod n)) 2) (isGSystemSymmetry_one _ 2)
        (ketBra (paradoxPsi3 n a b c 0) (paradoxPsi3 n a b c 0)) := by
  rw [(invTrace_one_ketBra_paradoxPsi3 ha b c θ).2, (invTrace_one_ketBra_paradoxPsi3 ha b c 0).2]

/-- Sharpness of $2a \neq 0$ in `invTrace_one_ketBra_paradoxPsi3`: at $n = 4, a = 2, b = 1,
c = 0$, $a \neq 0$ and $2(a + b) \neq 0$ hold, yet $2a = 0$ causes $\theta$ to survive. -/
theorem invTrace_one_ketBra_paradoxPsi3_two_mul_a_eq_zero_counterexample :
    let a : ZMod 4 := 2; let b : ZMod 4 := 1; let c : ZMod 4 := 0
    a ≠ 0 ∧ 2 * (a + b) ≠ 0 ∧ 2 * a = 0 ∧
    invTrace 1 (1 : SystemMat (Multiplicative (ZMod 4)) 2) (isGSystemSymmetry_one _ 2)
        (ketBra (paradoxPsi3 4 a b c 0) (paradoxPsi3 4 a b c 0)) ≠
      invTrace 1 (1 : SystemMat (Multiplicative (ZMod 4)) 2) (isGSystemSymmetry_one _ 2)
        (ketBra (paradoxPsi3 4 a b c Real.pi) (paradoxPsi3 4 a b c Real.pi)) := by
  intro a b c
  have h2ab : 2 * (a + b) ≠ 0 := by decide
  refine ⟨by decide, h2ab, by decide, ?_⟩
  have htr (θ : ℝ) :
      invTrace 1 (1 : SystemMat (Multiplicative (ZMod 4)) 2) (isGSystemSymmetry_one _ 2)
          (ketBra (paradoxPsi3 4 a b c θ) (paradoxPsi3 4 a b c θ)) =
        invTwirlSym (Multiplicative (ZMod 4)) 2
          (ketBra (paradoxPsi2 4 a b θ) (paradoxPsi2 4 a b θ)) := by
    rw [invTrace_condTransMat_ketBra_paradoxPsi3 a b (Or.inl h2ab) c θ (isGSystemSymmetry_one _ 2)
      condTransMat_one.symm]
    split_ifs with hc
    · rw [invTwirlSym_ketBra_paradoxPsi2 h2ab θ]; abel
    · exact absurd (by decide) hc
  rw [htr 0, htr Real.pi]
  exact invTwirlSym_ketBra_paradoxPsi2_zero_ne_pi h2ab

/-! ### Center-of-mass invariant trace, unsigned-representative discrepancy, and balanced repair -/

private lemma invTrace_centerOfMassGen_ketBra_charState (n : ℕ) [NeZero n]
    {sh : (Fin 1 → Multiplicative (ZMod n)) → Multiplicative (ZMod n)}
    {U : SystemMat (Multiplicative (ZMod n)) 2} (hU : IsGSystemSymmetry U)
    (hf : U = condTransMat sh) (g : Multiplicative (ZMod n) → ZMod n)
    (hg : ∀ x : Multiplicative (ZMod n), sh (fun _ ↦ x) = Multiplicative.ofAdd (-g x))
    (l p : Fin 2 → Multiplicative (ZMod n)) :
    invTrace 1 U hU (ketBra (charState l 1) (charState p 1)) =
      if Multiplicative.toAdd (l 1) - g (l 0) = Multiplicative.toAdd (p 1) - g (p 0) then
        ketBra (charState (fun _ : Fin 1 ↦ l 0) 1) (charState (fun _ : Fin 1 ↦ p 0) 1)
      else 0 := by
  rw [invTrace_ketBra_charState_of_eq_condTransMat hU hf]
  have hshift (x y : Multiplicative (ZMod n)) :
      sh (fun _ : Fin 1 ↦ x) * y = Multiplicative.ofAdd (Multiplicative.toAdd y - g x) := by
    have hy : Multiplicative.ofAdd (Multiplicative.toAdd y) = y := rfl
    nth_rw 1 [← hy]
    rw [hg x, ← ofAdd_add, sub_eq_add_neg, add_comm]
  simp only [hshift, Equiv.apply_eq_iff_eq]

/-- Explicit action of the center-of-mass invariant trace (`ZMod.val` convention) on
$|\mathbf{l};\mathbf{1}\rangle\langle\mathbf{p};\mathbf{1}|$ (`qrf.tex:1093`). -/
theorem invTrace_centerOfMassSymmetry_ketBra_charState (n : ℕ) [NeZero n] (m : Fin 2 → ℝ)
    (l p : Fin 2 → Multiplicative (ZMod n)) :
    invTrace 1 (centerOfMassSymmetry n m) (isGSystemSymmetry_centerOfMassSymmetry n m)
        (ketBra (charState l 1) (charState p 1)) =
      if Multiplicative.toAdd (l 1) -
            (⌊m 1 * ((Multiplicative.toAdd (l 0)).val : ℝ) / (m 0 + m 1)⌋ : ZMod n) =
          Multiplicative.toAdd (p 1) -
            (⌊m 1 * ((Multiplicative.toAdd (p 0)).val : ℝ) / (m 0 + m 1)⌋ : ZMod n) then
        ketBra (charState (fun _ : Fin 1 ↦ l 0) 1) (charState (fun _ : Fin 1 ↦ p 0) 1)
      else 0 :=
  invTrace_centerOfMassGen_ketBra_charState n (isGSystemSymmetry_centerOfMassSymmetry n m)
    (centerOfMassSymmetry_def n m)
    (fun x ↦ (⌊m 1 * ((Multiplicative.toAdd x).val : ℝ) / (m 0 + m 1)⌋ : ZMod n))
    (fun x ↦ by
      rw [centerOfMassShift_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      have hidx : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
      rw [hidx]) l p

/-- Statement discrepancy witness (`n = 5, a = 1, b = 1, c = 0, m = ![1, 1]`): under `[0, n)`
representatives (`ZMod.val`), `centerOfMassSymmetry` satisfies all standing hypotheses yet maps
the cross terms to zero, erasing $\theta$ and violating `qrf.tex:1098`. -/
theorem invTrace_centerOfMassSymmetry_counterexample :
    let a : ZMod 5 := 1; let b : ZMod 5 := 1; let c : ZMod 5 := 0; let m : Fin 2 → ℝ := ![1, 1]
    a ≠ 0 ∧ 2 * a ≠ 0 ∧ 2 * (a + b) ≠ 0 ∧
    0 ≤ m 0 ∧ 0 ≤ m 1 ∧ 0 < m 0 + m 1 ∧ m 0 * (a.val : ℝ) = m 1 * (b.val : ℝ) ∧
    invTrace 1 (centerOfMassSymmetry 5 m) (isGSystemSymmetry_centerOfMassSymmetry 5 m)
        (ketBra (paradoxPsi3 5 a b c 0) (paradoxPsi3 5 a b c 0)) =
      invTrace 1 (centerOfMassSymmetry 5 m) (isGSystemSymmetry_centerOfMassSymmetry 5 m)
        (ketBra (paradoxPsi3 5 a b c Real.pi) (paradoxPsi3 5 a b c Real.pi)) ∧
    invTrace 1 (centerOfMassSymmetry 5 m) (isGSystemSymmetry_centerOfMassSymmetry 5 m)
        (ketBra (paradoxPsi3 5 a b c 0) (paradoxPsi3 5 a b c 0)) ≠
      invTwirlSym (Multiplicative (ZMod 5)) 2
        (ketBra (paradoxPsi2 5 a b 0) (paradoxPsi2 5 a b 0)) ∧
    ¬ ObsEquiv
        (invTrace 1 (centerOfMassSymmetry 5 m) (isGSystemSymmetry_centerOfMassSymmetry 5 m)
          (ketBra (paradoxPsi3 5 a b c 0) (paradoxPsi3 5 a b c 0)))
        (ketBra (paradoxPsi2 5 a b 0) (paradoxPsi2 5 a b 0)) := by
  intro a b c m
  have h2ab : 2 * (a + b) ≠ 0 := by decide
  let h : Fin 1 → Multiplicative (ZMod 5) := fun _ ↦ Multiplicative.ofAdd (a + b)
  let j : Fin 1 → Multiplicative (ZMod 5) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
  have hne_lp : centerOfMassShift 5 m h * Multiplicative.ofAdd (a + c) ≠
      centerOfMassShift 5 m j * Multiplicative.ofAdd (-a + c) := by
    rw [centerOfMassShift_apply, centerOfMassShift_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_two]
    have hidx : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
    have hf1 : ⌊m 1 * ((Multiplicative.toAdd (h 0)).val : ℝ) / (m 0 + m 1)⌋ = 1 := by
      rw [show (Multiplicative.toAdd (h 0)).val = 2 by decide]
      simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]; norm_num
    have hf2 : ⌊m 1 * ((Multiplicative.toAdd (j 0)).val : ℝ) / (m 0 + m 1)⌋ = 1 := by
      rw [show (Multiplicative.toAdd (j 0)).val = 3 by decide]
      simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hidx, hf1, hf2]; decide
  have htr_eq (θ : ℝ) :
      invTrace 1 (centerOfMassSymmetry 5 m) (isGSystemSymmetry_centerOfMassSymmetry 5 m)
          (ketBra (paradoxPsi3 5 a b c θ) (paradoxPsi3 5 a b c θ)) =
        ((2 * ((5 : ℕ) : ℂ))⁻¹) • ketBra (charState h 1) (charState h 1) +
        ((2 * ((5 : ℕ) : ℂ))⁻¹) • ketBra (charState j 1) (charState j 1) +
        ((2 * ((5 : ℕ) : ℂ))⁻¹) • nonTrivSectorProj h +
        ((2 * ((5 : ℕ) : ℂ))⁻¹) • nonTrivSectorProj j := by
    rw [invTrace_condTransMat_ketBra_paradoxPsi3 a b (Or.inl h2ab) c θ
      (isGSystemSymmetry_centerOfMassSymmetry 5 m) (centerOfMassSymmetry_def 5 m)]
    split_ifs with hc
    · exact absurd hc hne_lp
    · rw [add_zero]
  have hneq : invTrace 1 (centerOfMassSymmetry 5 m) (isGSystemSymmetry_centerOfMassSymmetry 5 m)
      (ketBra (paradoxPsi3 5 a b c 0) (paradoxPsi3 5 a b c 0)) ≠
      invTwirlSym (Multiplicative (ZMod 5)) 2
        (ketBra (paradoxPsi2 5 a b 0) (paradoxPsi2 5 a b 0)) := fun hc ↦ by
    have hhj : h ≠ j := fun hf ↦ h2ab ((neg_eq_self_iff_two_mul (a + b)).mp
      (Multiplicative.ofAdd.injective (congrFun hf 0)).symm)
    have hent := congrArg (fun M ↦
      ⟪charState (N := 2) h 1, Matrix.toEuclideanLin M (charState (N := 2) j 1)⟫_ℂ) hc
    rw [htr_eq 0, inner_charState_one_incohMix hhj,
      inner_charState_one_invTwirlSym_ketBra_paradoxPsi2 h2ab 0] at hent
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero] at hent
    norm_num at hent
  refine ⟨by decide, by decide, h2ab, by simp [m], by simp [m], by simp [m], by simp [m, a, b],
    by rw [htr_eq 0, htr_eq Real.pi], hneq, fun hobs ↦ hneq ?_⟩
  rw [obsEquiv_iff_invTwirlSym_eq] at hobs
  rwa [invTwirlSym_eq_self_iff.mpr (invTrace_mem_invSubalgebra _ _ _ _)] at hobs

/-- Balanced-representative center-of-mass conditional shift using `ZMod.valMinAbs`
(`qrf.tex:718, 1093-1103`). -/
noncomputable def centerOfMassBalancedShift (n : ℕ) {N : ℕ} (m : Fin N → ℝ)
    (h : Fin (N - 1) → Multiplicative (ZMod n)) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd
    (-(⌊(∑ j : Fin (N - 1),
        m ⟨j.val + 1, by omega⟩ * ((Multiplicative.toAdd (h j)).valMinAbs : ℝ)) /
      (∑ i : Fin N, m i)⌋ : ZMod n))

/-- Evaluation of `centerOfMassBalancedShift`. -/
theorem centerOfMassBalancedShift_apply (n : ℕ) {N : ℕ} (m : Fin N → ℝ)
    (h : Fin (N - 1) → Multiplicative (ZMod n)) :
    centerOfMassBalancedShift n m h =
      Multiplicative.ofAdd
        (-(⌊(∑ j : Fin (N - 1),
            m ⟨j.val + 1, by omega⟩ * ((Multiplicative.toAdd (h j)).valMinAbs : ℝ)) /
          (∑ i : Fin N, m i)⌋ : ZMod n)) := by rfl

/-- Balanced-representative center-of-mass conditional global translation operator. -/
noncomputable def centerOfMassBalancedSymmetry (n : ℕ) {N : ℕ} [NeZero N] (m : Fin N → ℝ) :
    SystemMat (Multiplicative (ZMod n)) N :=
  condTransMat (centerOfMassBalancedShift n m)

/-- Defining equality of `centerOfMassBalancedSymmetry`. -/
theorem centerOfMassBalancedSymmetry_def (n : ℕ) {N : ℕ} [NeZero N] (m : Fin N → ℝ) :
    centerOfMassBalancedSymmetry n m = condTransMat (centerOfMassBalancedShift n m) := by rfl

/-- `centerOfMassBalancedSymmetry` is a $\mathcal{G}$-system symmetry. -/
theorem isGSystemSymmetry_centerOfMassBalancedSymmetry (n : ℕ) [NeZero n] {N : ℕ} [NeZero N]
    (m : Fin N → ℝ) :
    IsGSystemSymmetry (centerOfMassBalancedSymmetry n m) :=
  isGSystemSymmetry_condTransMat (centerOfMassBalancedShift n m)

/-- Explicit action of the balanced center-of-mass invariant trace on
$|\mathbf{l};\mathbf{1}\rangle\langle\mathbf{p};\mathbf{1}|$ (`qrf.tex:1093`). -/
theorem invTrace_centerOfMassBalancedSymmetry_ketBra_charState (n : ℕ) [NeZero n]
    (m : Fin 2 → ℝ) (l p : Fin 2 → Multiplicative (ZMod n)) :
    invTrace 1 (centerOfMassBalancedSymmetry n m)
        (isGSystemSymmetry_centerOfMassBalancedSymmetry n m)
        (ketBra (charState l 1) (charState p 1)) =
      if Multiplicative.toAdd (l 1) -
            (⌊m 1 * ((Multiplicative.toAdd (l 0)).valMinAbs : ℝ) / (m 0 + m 1)⌋ : ZMod n) =
          Multiplicative.toAdd (p 1) -
            (⌊m 1 * ((Multiplicative.toAdd (p 0)).valMinAbs : ℝ) / (m 0 + m 1)⌋ : ZMod n) then
        ketBra (charState (fun _ : Fin 1 ↦ l 0) 1) (charState (fun _ : Fin 1 ↦ p 0) 1)
      else 0 :=
  invTrace_centerOfMassGen_ketBra_charState n (isGSystemSymmetry_centerOfMassBalancedSymmetry n m)
    (centerOfMassBalancedSymmetry_def n m)
    (fun x ↦ (⌊m 1 * ((Multiplicative.toAdd x).valMinAbs : ℝ) / (m 0 + m 1)⌋ : ZMod n))
    (fun x ↦ by
      rw [centerOfMassBalancedShift_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      have hidx : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
      rw [hidx]) l p

/-- Under $a + b \neq 0$ and $2|a + b| < n$, we have $2(a + b) \neq 0$ in $\mathbb{Z}_n$. -/
theorem two_mul_add_ne_zero_of_two_mul_natAbs_lt {n : ℕ} {a b : ℤ}
    (hab0 : a + b ≠ 0) (habn : 2 * (a + b).natAbs < n) :
    (2 : ZMod n) * ((a : ZMod n) + (b : ZMod n)) ≠ 0 := by
  intro hc
  have hndvd : n ∣ (2 * (a + b)).natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (by push_cast; exact hc))
  have hpos : 0 < (2 * (a + b)).natAbs := by
    rw [Int.natAbs_mul]; exact mul_pos (by norm_num) (Int.natAbs_pos.mpr hab0)
  have hle : n ≤ (2 * (a + b)).natAbs := Nat.le_of_dvd hpos hndvd
  have habs : (2 * (a + b)).natAbs = 2 * (a + b).natAbs := by rw [Int.natAbs_mul]; rfl
  omega

private lemma valMinAbs_intCast_of_two_mul_natAbs_lt {n : ℕ} [NeZero n] {d : ℤ}
    (hd : 2 * d.natAbs < n) : ((d : ZMod n)).valMinAbs = d :=
  (ZMod.valMinAbs_spec (d : ZMod n) d).mpr ⟨rfl, by omega, by omega⟩

/-- Sharp repair of `qrf.tex:1098` under balanced representatives: whenever $a + b \neq 0$,
$2|a + b| < n$, $m_0 + m_1 > 0$, and $m_0 a = m_1 b$,
$\mathrm{Trinv}_3^U|\Psi\rangle\langle\Psi| = \Pi_{\mathrm{inv}}|\psi\rangle\langle\psi|$. -/
theorem invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3 {n : ℕ} [NeZero n]
    {a b : ℤ} (hab0 : a + b ≠ 0) (habn : 2 * (a + b).natAbs < n) {m : Fin 2 → ℝ}
    (hm : 0 < m 0 + m 1) (hbal : m 0 * (a : ℝ) = m 1 * (b : ℝ)) (c : ZMod n) (θ : ℝ) :
    invTrace 1 (centerOfMassBalancedSymmetry n m)
        (isGSystemSymmetry_centerOfMassBalancedSymmetry n m)
        (ketBra (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c θ)
          (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c θ)) =
      invTwirlSym (Multiplicative (ZMod n)) 2
        (ketBra (paradoxPsi2 n (a : ZMod n) (b : ZMod n) θ)
          (paradoxPsi2 n (a : ZMod n) (b : ZMod n) θ)) := by
  have h2ab := two_mul_add_ne_zero_of_two_mul_natAbs_lt hab0 habn
  let h : Fin 1 → Multiplicative (ZMod n) :=
    fun _ ↦ Multiplicative.ofAdd ((a : ZMod n) + (b : ZMod n))
  let j : Fin 1 → Multiplicative (ZMod n) :=
    fun _ ↦ Multiplicative.ofAdd (-((a : ZMod n) + (b : ZMod n)))
  have h_fl : ⌊m 1 * (((Multiplicative.toAdd (h 0)).valMinAbs) : ℝ) / (m 0 + m 1)⌋ = a := by
    have hv : (Multiplicative.toAdd (h 0)).valMinAbs = a + b := by
      change (((a : ZMod n) + (b : ZMod n))).valMinAbs = a + b
      rw [← Int.cast_add]; exact valMinAbs_intCast_of_two_mul_natAbs_lt habn
    have hmul : m 1 * (((a + b : ℤ) : ℝ)) = (m 0 + m 1) * (a : ℝ) := by
      push_cast; linear_combination -hbal
    rw [hv, hmul, mul_div_cancel_left₀ _ (ne_of_gt hm), Int.floor_intCast]
  have j_fl : ⌊m 1 * (((Multiplicative.toAdd (j 0)).valMinAbs) : ℝ) / (m 0 + m 1)⌋ = -a := by
    have hv : (Multiplicative.toAdd (j 0)).valMinAbs = -(a + b) := by
      change (-((a : ZMod n) + (b : ZMod n))).valMinAbs = -(a + b)
      rw [← Int.cast_add, ← Int.cast_neg]
      exact valMinAbs_intCast_of_two_mul_natAbs_lt (by rwa [Int.natAbs_neg])
    have hmul : m 1 * (((-(a + b) : ℤ) : ℝ)) = (m 0 + m 1) * ((-a : ℤ) : ℝ) := by
      push_cast; linear_combination hbal
    rw [hv, hmul, mul_div_cancel_left₀ _ (ne_of_gt hm), Int.floor_intCast]
  have hcond : centerOfMassBalancedShift n m h * Multiplicative.ofAdd ((a : ZMod n) + c) =
      centerOfMassBalancedShift n m j * Multiplicative.ofAdd (-(a : ZMod n) + c) := by
    rw [centerOfMassBalancedShift_apply, centerOfMassBalancedShift_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_two]
    have hidx : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
    rw [hidx, h_fl, j_fl, ← ofAdd_add, ← ofAdd_add, Equiv.apply_eq_iff_eq]; push_cast; ring
  rw [invTrace_condTransMat_ketBra_paradoxPsi3 (a : ZMod n) (b : ZMod n) (Or.inl h2ab) c θ
    (isGSystemSymmetry_centerOfMassBalancedSymmetry n m) (centerOfMassBalancedSymmetry_def n m)]
  split_ifs with hc
  · rw [invTwirlSym_ketBra_paradoxPsi2 h2ab θ]; abel
  · exact absurd hcond hc

/-- Observational equivalence of the balanced center-of-mass invariant trace with
$|\psi\rangle\langle\psi|$ (`qrf.tex:1098`). -/
theorem obsEquiv_invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3 {n : ℕ} [NeZero n]
    {a b : ℤ} (hab0 : a + b ≠ 0) (habn : 2 * (a + b).natAbs < n) {m : Fin 2 → ℝ}
    (hm : 0 < m 0 + m 1) (hbal : m 0 * (a : ℝ) = m 1 * (b : ℝ)) (c : ZMod n) (θ : ℝ) :
    ObsEquiv
      (invTrace 1 (centerOfMassBalancedSymmetry n m)
        (isGSystemSymmetry_centerOfMassBalancedSymmetry n m)
        (ketBra (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c θ)
          (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c θ)))
      (ketBra (paradoxPsi2 n (a : ZMod n) (b : ZMod n) θ)
        (paradoxPsi2 n (a : ZMod n) (b : ZMod n) θ)) := by
  rw [invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3 hab0 habn hm hbal c θ,
    obsEquiv_iff_invTwirlSym_eq, invTwirlSym_idem]

/-- Uniqueness up to symmetry equivalence of the pure alignable state recovered from the balanced
center-of-mass invariant trace (`qrf.tex:1100-1102`). -/
theorem pureSymEquiv_of_obsEquiv_invTrace_centerOfMassBalancedSymmetry {n : ℕ} [NeZero n]
    {a b : ℤ} (hab0 : a + b ≠ 0) (habn : 2 * (a + b).natAbs < n) {m : Fin 2 → ℝ}
    (hm : 0 < m 0 + m 1) (hbal : m 0 * (a : ℝ) = m 1 * (b : ℝ)) (c : ZMod n) (θ : ℝ)
    {ψ' : SystemSpace (Multiplicative (ZMod n)) 2} (hψ' : IsAlignable ψ')
    (hobs : ObsEquiv
      (invTrace 1 (centerOfMassBalancedSymmetry n m)
        (isGSystemSymmetry_centerOfMassBalancedSymmetry n m)
        (ketBra (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c θ)
          (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c θ)))
      (ketBra ψ' ψ')) :
    PureSymEquiv ψ' (paradoxPsi2 n (a : ZMod n) (b : ZMod n) θ) ∧
      PureSymEquiv ψ' (paradoxPsi2Aligned n (a : ZMod n) (b : ZMod n) θ) := by
  have h2ab := two_mul_add_ne_zero_of_two_mul_natAbs_lt hab0 habn
  have hobs2 := obsEquiv_invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3
    hab0 habn hm hbal c θ
  rw [obsEquiv_iff_invTwirlSym_eq] at hobs hobs2
  have hpe1 : PureSymEquiv ψ' (paradoxPsi2 n (a : ZMod n) (b : ZMod n) θ) :=
    (pureSymEquiv_iff_obsEquiv_of_isAlignable hψ' (isAlignable_paradoxPsi2 h2ab θ)).mpr
      (obsEquiv_iff_invTwirlSym_eq.mpr (hobs.symm.trans hobs2))
  exact ⟨hpe1, pureSymEquiv_trans hpe1 (pureSymEquiv_paradoxPsi2_paradoxPsi2Aligned h2ab θ).1⟩

/-- Phase preservation of the balanced center-of-mass invariant trace: $\theta = 0$ and
$\theta = \pi$ produce distinct invariant traces (`qrf.tex:1104`). -/
theorem invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3_zero_ne_pi {n : ℕ} [NeZero n]
    {a b : ℤ} (hab0 : a + b ≠ 0) (habn : 2 * (a + b).natAbs < n) {m : Fin 2 → ℝ}
    (hm : 0 < m 0 + m 1) (hbal : m 0 * (a : ℝ) = m 1 * (b : ℝ)) (c : ZMod n) :
    invTrace 1 (centerOfMassBalancedSymmetry n m)
        (isGSystemSymmetry_centerOfMassBalancedSymmetry n m)
        (ketBra (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c 0)
          (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c 0)) ≠
      invTrace 1 (centerOfMassBalancedSymmetry n m)
        (isGSystemSymmetry_centerOfMassBalancedSymmetry n m)
        (ketBra (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c Real.pi)
          (paradoxPsi3 n (a : ZMod n) (b : ZMod n) c Real.pi)) := by
  rw [invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3 hab0 habn hm hbal c 0,
    invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3 hab0 habn hm hbal c Real.pi]
  exact invTwirlSym_ketBra_paradoxPsi2_zero_ne_pi
    (two_mul_add_ne_zero_of_two_mul_natAbs_lt hab0 habn)

end Papers.arxiv_2011_01951
