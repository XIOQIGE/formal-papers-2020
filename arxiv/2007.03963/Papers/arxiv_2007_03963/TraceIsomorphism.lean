module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjie Lv, Xian Lian, Ruihu Li, Hanxu Hou,
   "Additive Conjucyclic Codes over $\F_{q^2}$: Trace Correspondence and Applications to Quantum
   Codes", arXiv:2007.03963v3, https://arxiv.org/abs/2007.03963. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03963.Defs

/-!
# Trace Isomorphism Between Conjucyclic Codes and Cyclic Codes

Formalizes Section 3 (Proposition 3.1, Remark 3.2 / Equation (3.3), Equation (3.4), Proposition 3.4,
and Theorem 3.5) of `arXiv:2007.03963v3` (`Template-AIMS_Mathematics.tex`).

## Main declarations

* `traceCoordEquiv`: Proposition 3.1, the $\mathbb{F}_q$-linear isomorphism
  $\varphi_\beta : \mathbb{F}_{q^2} \simeqₗ[\mathbb{F}_q] \mathbb{F}_q \times \mathbb{F}_q$
  given by $\varphi_\beta(\alpha) = (\mathrm{Tr}(\beta\alpha), \mathrm{Tr}(\bar{\beta}\alpha))$.
* `traceCoordEquiv_symm_formula` and `traceCoordEquiv_symm_apply`: Remark 3.2 / Equation (3.3),
  the explicit inverse formula for $\varphi_\beta$.
* `traceInterleaveEquiv` and `traceFlatEquiv`: Equation (3.4), the $\mathbb{F}_q$-linear
  isomorphism
  $\Psi_\beta = \varsigma \circ \Phi : \mathbb{F}_{q^2}^n \simeqₗ[\mathbb{F}_q] \mathbb{F}_q^{2n}$.
* `traceFlatEquiv_conjucyclicShift`, `traceFlatEquiv_iterate_conjucyclicShift`, and
  `traceFlatEquiv_symm_iterate_cyclicShift`: Proposition 3.4,
  $\Psi_\beta(T^i(\vec{\alpha})) = \sigma^i(\Psi_\beta(\vec{\alpha}))$ for all $i \ge 0$.
* `isConjucyclicCode_iff_isCyclicCode`, `symplecticWeight_traceInterleaveEquiv`, and
  `hammingMinDist_eq_symplecticMinWeight`: Theorem 3.5, bijective correspondence between
  $\mathbb{F}_q$-linear additive conjucyclic codes of length $n$ over $\mathbb{F}_{q^2}$ and
  $q$-ary linear cyclic codes of length $2n$,
  with $w_h(\mathscr{C}) = w_s(\Psi_\beta(\mathscr{C}))$.

## Source correspondence

* Proposition 3.1 & Remark 3.2 (`Template-AIMS_Mathematics.tex`, lines 202–264)
* Equation (3.4) & Proposition 3.4 (`Template-AIMS_Mathematics.tex`, lines 316–357)
* Theorem 3.5 (`Template-AIMS_Mathematics.tex`, lines 361–370)
-/

public section

namespace Papers.arxiv_2007_03963

open TauCeti

/-! ### Coordinate trace isomorphism -/

section CoordinateTrace

/-- The $\mathbb{F}_q$-linear coordinate trace map
$\phi(\alpha) = (\mathrm{Tr}(\beta\alpha), \mathrm{Tr}(\bar{\beta}\alpha))$. -/
noncomputable def traceCoordLinearMap {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (β : Fq2) :
    Fq2 →ₗ[Fq] Fq × Fq where
  toFun α := (Algebra.trace Fq Fq2 (β * α), Algebra.trace Fq Fq2 (conj Fq Fq2 β * α))
  map_add' α₁ α₂ := by
    ext <;> simp [mul_add, map_add]
  map_smul' c α := by
    ext
    · simp only [RingHom.id_apply, Prod.smul_fst, mul_smul_comm, map_smul, smul_eq_mul]
    · simp only [RingHom.id_apply, Prod.smul_snd, mul_smul_comm, map_smul, smul_eq_mul]

/-- Evaluation of `traceCoordLinearMap`. -/
@[simp]
theorem traceCoordLinearMap_apply {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (β : Fq2) (α : Fq2) :
    traceCoordLinearMap β α =
      (Algebra.trace Fq Fq2 (β * α), Algebra.trace Fq Fq2 (conj Fq Fq2 β * α)) := by
  simp [traceCoordLinearMap]

/-- Injectivity of `traceCoordLinearMap` when $\beta$ is a primitive element of
$\mathbb{F}_{q^2}$ (Proposition 3.1). -/
theorem traceCoordLinearMap_injective {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    Function.Injective (traceCoordLinearMap (Fq := Fq) β) := by
  intro α₁ α₂ hα
  suffices h0 : α₁ - α₂ = 0 from sub_eq_zero.mp h0
  set δ := α₁ - α₂
  have hδ : traceCoordLinearMap (Fq := Fq) β δ = 0 := by
    rw [map_sub, hα, sub_self]
  have h1 : Algebra.trace Fq Fq2 (β * δ) = 0 := congrArg Prod.fst hδ
  have h2 : Algebra.trace Fq Fq2 (conj Fq Fq2 β * δ) = 0 := congrArg Prod.snd hδ
  have he1 : β * δ + conj Fq Fq2 β * conj Fq Fq2 δ = 0 := by
    have h0 : algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (β * δ)) = 0 := by simp [h1]
    rw [algebraMap_trace hq2, map_mul] at h0
    exact h0
  have he2 : conj Fq Fq2 β * δ + β * conj Fq Fq2 δ = 0 := by
    have h0 : algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (conj Fq Fq2 β * δ)) = 0 := by
      rw [h2, map_zero]
    rw [algebraMap_trace hq2, map_mul, conj_conj hq2] at h0
    exact h0
  have hsum : (β + conj Fq Fq2 β) * (δ + conj Fq Fq2 δ) = 0 := by
    calc (β + conj Fq Fq2 β) * (δ + conj Fq Fq2 δ)
        = (β * δ + conj Fq Fq2 β * conj Fq Fq2 δ) +
            (conj Fq Fq2 β * δ + β * conj Fq Fq2 δ) := by ring
      _ = 0 := by rw [he1, he2, add_zero]
  have hdiff : (β - conj Fq Fq2 β) * (δ - conj Fq Fq2 δ) = 0 := by
    calc (β - conj Fq Fq2 β) * (δ - conj Fq Fq2 δ)
        = (β * δ + conj Fq Fq2 β * conj Fq Fq2 δ) -
            (conj Fq Fq2 β * δ + β * conj Fq Fq2 δ) := by ring
      _ = 0 := by rw [he1, he2, sub_self]
  have hd_add : δ + conj Fq Fq2 δ = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (primitive_add_conj_ne_zero hq2 hβ)
  have hd_sub : δ - conj Fq Fq2 δ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (primitive_sub_conj_ne_zero hq2 hβ)
  have h2δ : (2 : Fq2) * δ = 0 := by
    calc (2 : Fq2) * δ = (δ + conj Fq Fq2 δ) + (δ - conj Fq Fq2 δ) := by ring
      _ = 0 := by rw [hd_add, hd_sub, add_zero]
  rcases mul_eq_zero.mp h2δ with htwo | h0
  · have hconj_eq : conj Fq Fq2 δ = δ := by
      calc conj Fq Fq2 δ = (δ + conj Fq Fq2 δ) + δ - (2 : Fq2) * δ := by ring
        _ = δ := by rw [hd_add, htwo]; ring
    rcases exists_algebraMap_eq_of_conj_eq hconj_eq with ⟨c, hc_eq⟩
    have hc : c * Algebra.trace Fq Fq2 β = 0 := by
      have h1' : Algebra.trace Fq Fq2 (c • β) = 0 := by
        rw [Algebra.smul_def, mul_comm, hc_eq]
        exact h1
      rwa [map_smul, smul_eq_mul] at h1'
    have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right (trace_primitive_ne_zero hq2 hβ)
    rw [← hc_eq, hc0, map_zero]
  · exact h0

/-- Proposition 3.1: For any primitive element $\beta$ of $\mathbb{F}_{q^2}$, the map
$\phi(\alpha) = (\mathrm{Tr}(\beta\alpha), \mathrm{Tr}(\bar{\beta}\alpha))$ is an
$\mathbb{F}_q$-linear isomorphism $\mathbb{F}_{q^2} \simeqₗ[\mathbb{F}_q] \mathbb{F}_q^2$. -/
noncomputable def traceCoordEquiv {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) :
    Fq2 ≃ₗ[Fq] Fq × Fq :=
  LinearEquiv.ofBijective (traceCoordLinearMap β)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨traceCoordLinearMap_injective hq2 hβ, by
        simp [Module.card_eq_pow_finrank (K := Fq) (V := Fq2), hq2, sq]⟩)

/-- Evaluation of `traceCoordEquiv`. -/
@[simp]
theorem traceCoordEquiv_apply {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (α : Fq2) :
    traceCoordEquiv hq2 hβ α =
      (Algebra.trace Fq Fq2 (β * α), Algebra.trace Fq Fq2 (conj Fq Fq2 β * α)) := by
  rw [traceCoordEquiv, LinearEquiv.ofBijective_apply]
  rfl

/-- Remark 3.2, Equation (3.3): Every $\alpha \in \mathbb{F}_{q^2}$ is recovered from
$(\mathrm{Tr}(\beta\alpha), \mathrm{Tr}(\bar{\beta}\alpha))$ by
$\alpha = (\beta - \beta^{2q-1})^{-1}\mathrm{Tr}(\beta\alpha) -
\beta^{q-1}(\beta - \beta^{2q-1})^{-1}\mathrm{Tr}(\bar{\beta}\alpha)$. -/
theorem traceCoordEquiv_symm_formula {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (α : Fq2) :
    α = (β - β ^ (2 * Fintype.card Fq - 1))⁻¹ *
          algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (β * α)) -
        β ^ (Fintype.card Fq - 1) * (β - β ^ (2 * Fintype.card Fq - 1))⁻¹ *
          algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (conj Fq Fq2 β * α)) := by
  have hden : β - β ^ (2 * Fintype.card Fq - 1) ≠ 0 :=
    primitive_sub_pow_two_mul_q_sub_one_ne_zero hq2 hβ
  have hq : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have hpow1 : β ^ (Fintype.card Fq - 1) * β = β ^ Fintype.card Fq := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  have hpow2 : β ^ (Fintype.card Fq - 1) * β ^ Fintype.card Fq = β ^ (2 * Fintype.card Fq - 1) := by
    rw [← pow_add, show Fintype.card Fq - 1 + Fintype.card Fq = 2 * Fintype.card Fq - 1 by omega]
  set D := β - β ^ (2 * Fintype.card Fq - 1)
  apply mul_left_cancel₀ hden
  calc D * α
      = β * α - β ^ (2 * Fintype.card Fq - 1) * α := by simp [D, sub_mul]
    _ = β * α - β ^ (Fintype.card Fq - 1) * (β ^ Fintype.card Fq * α) := by
          rw [← hpow2]; ring
    _ = (β * α + β ^ Fintype.card Fq * conj Fq Fq2 α) -
          β ^ (Fintype.card Fq - 1) * (β ^ Fintype.card Fq * α + β * conj Fq Fq2 α) := by
          calc β * α - β ^ (Fintype.card Fq - 1) * (β ^ Fintype.card Fq * α)
              = (β * α + β ^ Fintype.card Fq * conj Fq Fq2 α) -
                  β ^ (Fintype.card Fq - 1) * (β ^ Fintype.card Fq * α) -
                  (β ^ (Fintype.card Fq - 1) * β) * conj Fq Fq2 α := by
                  rw [hpow1]; ring
            _ = (β * α + β ^ Fintype.card Fq * conj Fq Fq2 α) -
                  β ^ (Fintype.card Fq - 1) * (β ^ Fintype.card Fq * α + β * conj Fq Fq2 α) := by
                  ring
    _ = (β * α + conj Fq Fq2 (β * α)) -
          β ^ (Fintype.card Fq - 1) * (conj Fq Fq2 β * α + conj Fq Fq2 (conj Fq Fq2 β * α)) := by
          rw [map_mul, map_mul, conj_conj hq2]
          simp only [conj_apply]
    _ = algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (β * α)) -
          β ^ (Fintype.card Fq - 1) *
            algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (conj Fq Fq2 β * α)) := by
          rw [algebraMap_trace hq2, algebraMap_trace hq2]
    _ = (D * D⁻¹) * algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (β * α)) -
          β ^ (Fintype.card Fq - 1) * (D * D⁻¹) *
            algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (conj Fq Fq2 β * α)) := by
          rw [mul_inv_cancel₀ hden]; ring
    _ = D * (D⁻¹ * algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (β * α)) -
          β ^ (Fintype.card Fq - 1) * D⁻¹ *
            algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (conj Fq Fq2 β * α))) := by
          ring

/-- Explicit evaluation of `(traceCoordEquiv hq2 hβ).symm` (Equation (3.3)). -/
theorem traceCoordEquiv_symm_apply {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (p : Fq × Fq) :
    (traceCoordEquiv hq2 hβ).symm p =
      (β - β ^ (2 * Fintype.card Fq - 1))⁻¹ * algebraMap Fq Fq2 p.1 -
        β ^ (Fintype.card Fq - 1) * (β - β ^ (2 * Fintype.card Fq - 1))⁻¹ *
          algebraMap Fq Fq2 p.2 := by
  apply (traceCoordEquiv hq2 hβ).injective
  have h := traceCoordEquiv_symm_formula hq2 hβ ((traceCoordEquiv hq2 hβ).symm p)
  have h1 : Algebra.trace Fq Fq2 (β * (traceCoordEquiv hq2 hβ).symm p) = p.1 :=
    congrArg Prod.fst ((traceCoordEquiv hq2 hβ).apply_symm_apply p)
  have h2 : Algebra.trace Fq Fq2 (conj Fq Fq2 β * (traceCoordEquiv hq2 hβ).symm p) = p.2 :=
    congrArg Prod.snd ((traceCoordEquiv hq2 hβ).apply_symm_apply p)
  rw [h1, h2] at h
  exact congrArg (traceCoordEquiv hq2 hβ) h

end CoordinateTrace

/-! ### Vector-space trace isomorphism -/

section VectorTraceIsomorphism

/-- The interleaved trace isomorphism
$\mathbb{F}_{q^2}^n \simeqₗ[\mathbb{F}_q] (\mathbb{F}_q^n \times \mathbb{F}_q^n)$ sending
$\vec{\alpha} \mapsto ((\mathrm{Tr}(\beta\alpha_i))_i, (\mathrm{Tr}(\bar{\beta}\alpha_i))_i)$. -/
noncomputable def traceInterleaveEquiv {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) :
    (Fin n → Fq2) ≃ₗ[Fq] ((Fin n → Fq) × (Fin n → Fq)) where
  toFun v := (fun i ↦ Algebra.trace Fq Fq2 (β * v i),
    fun i ↦ Algebra.trace Fq Fq2 (conj Fq Fq2 β * v i))
  invFun p i := (traceCoordEquiv hq2 hβ).symm (p.1 i, p.2 i)
  left_inv v := by
    ext i
    exact (traceCoordEquiv hq2 hβ).symm_apply_apply (v i)
  right_inv p := by
    ext i
    · exact congrArg Prod.fst ((traceCoordEquiv hq2 hβ).apply_symm_apply (p.1 i, p.2 i))
    · exact congrArg Prod.snd ((traceCoordEquiv hq2 hβ).apply_symm_apply (p.1 i, p.2 i))
  map_add' u v := by
    ext i <;> simp [mul_add, map_add]
  map_smul' c v := by
    ext i
    · simp only [Pi.smul_apply, RingHom.id_apply, Prod.smul_fst, mul_smul_comm, map_smul,
        smul_eq_mul]
    · simp only [Pi.smul_apply, RingHom.id_apply, Prod.smul_snd, mul_smul_comm, map_smul,
        smul_eq_mul]

/-- First half of `traceInterleaveEquiv`. -/
@[simp]
theorem traceInterleaveEquiv_apply_fst {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (v : Fin n → Fq2) (i : Fin n) :
    (traceInterleaveEquiv hq2 hβ n v).1 i = Algebra.trace Fq Fq2 (β * v i) := by
  simp [traceInterleaveEquiv]

/-- Second half of `traceInterleaveEquiv`. -/
@[simp]
theorem traceInterleaveEquiv_apply_snd {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (v : Fin n → Fq2) (i : Fin n) :
    (traceInterleaveEquiv hq2 hβ n v).2 i = Algebra.trace Fq Fq2 (conj Fq Fq2 β * v i) := by
  simp [traceInterleaveEquiv]

/-- Canonical concatenation isomorphism
$(R^n \times R^n) \simeqₗ[R] (Fin (2 * n) → R)$ pairing the first $n$ and last $n$ coordinates. -/
def splitHalfEquiv (R : Type*) [Semiring R] (n : ℕ) :
    ((Fin n → R) × (Fin n → R)) ≃ₗ[R] (Fin (2 * n) → R) where
  toFun p i :=
    if h : (i : ℕ) < n then p.1 ⟨i, h⟩
    else p.2 ⟨(i : ℕ) - n, by omega⟩
  invFun w :=
    (fun i : Fin n ↦ w ⟨i, by omega⟩, fun i : Fin n ↦ w ⟨n + i, by omega⟩)
  left_inv p := by
    ext i <;> simp
  right_inv w := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      exact Fin.ext (by dsimp; omega)
  map_add' p q := by
    ext i
    dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> rfl
  map_smul' c p := by
    ext i
    dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    split_ifs <;> rfl

/-- Evaluation of `splitHalfEquiv` on the first $n$ indices. -/
@[simp]
theorem splitHalfEquiv_apply_left {R : Type*} [Semiring R] {n : ℕ}
    (p : (Fin n → R) × (Fin n → R)) (i : Fin n) :
    splitHalfEquiv R n p ⟨i, by omega⟩ = p.1 i := by
  simp [splitHalfEquiv]

/-- Evaluation of `splitHalfEquiv` on the last $n$ indices. -/
@[simp]
theorem splitHalfEquiv_apply_right {R : Type*} [Semiring R] {n : ℕ}
    (p : (Fin n → R) × (Fin n → R)) (i : Fin n) :
    splitHalfEquiv R n p ⟨n + i, by omega⟩ = p.2 i := by
  simp [splitHalfEquiv]

/-- Equation (3.4): The $\mathbb{F}_q$-linear isomorphism
$\Psi_\beta = \varsigma \circ \Phi : \mathbb{F}_{q^2}^n \simeqₗ[\mathbb{F}_q] \mathbb{F}_q^{2n}$
sending $(\alpha_0,\dots,\alpha_{n-1}) \mapsto
(\mathrm{Tr}(\beta\alpha_0),\dots,\mathrm{Tr}(\beta\alpha_{n-1}),
\mathrm{Tr}(\bar{\beta}\alpha_0),\dots,\mathrm{Tr}(\bar{\beta}\alpha_{n-1}))$. -/
noncomputable def traceFlatEquiv {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) :
    (Fin n → Fq2) ≃ₗ[Fq] (Fin (2 * n) → Fq) :=
  (traceInterleaveEquiv hq2 hβ n).trans (splitHalfEquiv Fq n)

/-- First $n$ coordinates of `traceFlatEquiv`. -/
@[simp]
theorem traceFlatEquiv_apply_left {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (v : Fin n → Fq2) (i : Fin n) :
    traceFlatEquiv hq2 hβ n v ⟨i, by omega⟩ = Algebra.trace Fq Fq2 (β * v i) := by
  simp [traceFlatEquiv]

/-- Last $n$ coordinates of `traceFlatEquiv`. -/
@[simp]
theorem traceFlatEquiv_apply_right {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (v : Fin n → Fq2) (i : Fin n) :
    traceFlatEquiv hq2 hβ n v ⟨n + i, by omega⟩ =
      Algebra.trace Fq Fq2 (conj Fq Fq2 β * v i) := by
  simp [traceFlatEquiv]

/-- Proposition 3.4 (base case $i = 1$): $\Psi_\beta(T(\vec{\alpha})) =
\sigma(\Psi_\beta(\vec{\alpha}))$ for every $\vec{\alpha} \in \mathbb{F}_{q^2}^n$. -/
theorem traceFlatEquiv_conjucyclicShift {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (v : Fin n → Fq2) :
    traceFlatEquiv hq2 hβ n (conjucyclicShift Fq Fq2 n v) =
      cyclicShift Fq (2 * n) (traceFlatEquiv hq2 hβ n v) := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    ext i
    rw [cyclicShift_apply]
    rcases i with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : (⟨0, hk⟩ : Fin (2 * (m + 1))) = ⟨(0 : Fin (m + 1)), by omega⟩ := rfl
      rw [h0, traceFlatEquiv_apply_left, conjucyclicShift_apply_zero]
      have hsymm : (cyclicShiftPerm (2 * (m + 1))).symm ⟨(0 : Fin (m + 1)), by omega⟩ =
          ⟨(m + 1) + (⟨m, by omega⟩ : Fin (m + 1)), by omega⟩ := by
        ext
        rw [cyclicShiftPerm_symm_apply_val]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hsymm, traceFlatEquiv_apply_right, ← trace_conj hq2]
      congr 1
      rw [map_mul, conj_conj hq2]
      rfl
    · by_cases hkm : k < m + 1
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
        have hidx : (⟨j + 1, hk⟩ : Fin (2 * (m + 1))) =
            ⟨(⟨j + 1, hkm⟩ : Fin (m + 1)), by omega⟩ := rfl
        rw [hidx, traceFlatEquiv_apply_left]
        have hval : conjucyclicShift Fq Fq2 (m + 1) v ⟨j + 1, hkm⟩ = v ⟨j, by omega⟩ :=
          conjucyclicShift_apply_succ v ⟨j, by omega⟩
        rw [hval]
        have hsymm : (cyclicShiftPerm (2 * (m + 1))).symm
            ⟨(⟨j + 1, hkm⟩ : Fin (m + 1)), by omega⟩ =
            ⟨(⟨j, by omega⟩ : Fin (m + 1)), by omega⟩ := by
          ext
          rw [cyclicShiftPerm_symm_apply_val]
          simp only
          have hmod : (j + 1 + (2 * (m + 1) - 1)) % (2 * (m + 1)) = j := by
            rw [show j + 1 + (2 * (m + 1) - 1) = j + 2 * (m + 1) by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          exact hmod
        rw [hsymm, traceFlatEquiv_apply_left]
      · by_cases hkeq : k = m + 1
        · subst hkeq
          have hidx : (⟨m + 1, hk⟩ : Fin (2 * (m + 1))) =
              ⟨(m + 1) + (0 : Fin (m + 1)), by omega⟩ := by
            ext; simp
          rw [hidx, traceFlatEquiv_apply_right, conjucyclicShift_apply_zero]
          have hsymm : (cyclicShiftPerm (2 * (m + 1))).symm
              ⟨(m + 1) + (0 : Fin (m + 1)), by omega⟩ =
              ⟨(⟨m, by omega⟩ : Fin (m + 1)), by omega⟩ := by
            ext
            rw [cyclicShiftPerm_symm_apply_val]
            simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]
            have hmod : (m + 1 + (2 * (m + 1) - 1)) % (2 * (m + 1)) = m := by
              rw [show m + 1 + (2 * (m + 1) - 1) = m + 2 * (m + 1) by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            exact hmod
          rw [hsymm, traceFlatEquiv_apply_left, ← trace_conj hq2]
          congr 1
          rw [map_mul, conj_conj hq2, conj_conj hq2]
          rfl
        · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (m + 1) + (j + 1) := ⟨k - (m + 2), by omega⟩
          have hj : j + 1 < m + 1 := by omega
          have hidx : (⟨(m + 1) + (j + 1), hk⟩ : Fin (2 * (m + 1))) =
              ⟨(m + 1) + (⟨j + 1, hj⟩ : Fin (m + 1)), by omega⟩ := rfl
          rw [hidx, traceFlatEquiv_apply_right]
          have hval : conjucyclicShift Fq Fq2 (m + 1) v ⟨j + 1, hj⟩ = v ⟨j, by omega⟩ :=
            conjucyclicShift_apply_succ v ⟨j, by omega⟩
          rw [hval]
          have hsymm : (cyclicShiftPerm (2 * (m + 1))).symm
              ⟨(m + 1) + (⟨j + 1, hj⟩ : Fin (m + 1)), by omega⟩ =
              ⟨(m + 1) + (⟨j, by omega⟩ : Fin (m + 1)), by omega⟩ := by
            ext
            rw [cyclicShiftPerm_symm_apply_val]
            simp only
            have hmod : (m + 1 + (j + 1) + (2 * (m + 1) - 1)) % (2 * (m + 1)) = m + 1 + j := by
              rw [show m + 1 + (j + 1) + (2 * (m + 1) - 1) = m + 1 + j + 2 * (m + 1) by omega,
                Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            exact hmod
          rw [hsymm, traceFlatEquiv_apply_right]

/-- Proposition 3.4 (iterated form): $\Psi_\beta(T^i(\vec{\alpha})) =
\sigma^i(\Psi_\beta(\vec{\alpha}))$ for every $i \ge 0$ and
$\vec{\alpha} \in \mathbb{F}_{q^2}^n$. -/
theorem traceFlatEquiv_iterate_conjucyclicShift {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (v : Fin n → Fq2) :
    ∀ i : ℕ, traceFlatEquiv hq2 hβ n ((conjucyclicShift Fq Fq2 n)^[i] v) =
      (cyclicShift Fq (2 * n))^[i] (traceFlatEquiv hq2 hβ n v)
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      traceFlatEquiv_conjucyclicShift,
      traceFlatEquiv_iterate_conjucyclicShift hq2 hβ n v i]

/-- Proposition 3.4 (inverse iterated form): $\Psi_\beta^{-1}(\sigma^i(\vec{w})) =
T^i(\Psi_\beta^{-1}(\vec{w}))$ for every $i \ge 0$ and $\vec{w} \in \mathbb{F}_q^{2n}$. -/
theorem traceFlatEquiv_symm_iterate_cyclicShift {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (w : Fin (2 * n) → Fq)
    (i : ℕ) :
    (traceFlatEquiv hq2 hβ n).symm ((cyclicShift Fq (2 * n))^[i] w) =
      (conjucyclicShift Fq Fq2 n)^[i] ((traceFlatEquiv hq2 hβ n).symm w) := by
  apply (traceFlatEquiv hq2 hβ n).injective
  rw [LinearEquiv.apply_symm_apply, traceFlatEquiv_iterate_conjucyclicShift,
    LinearEquiv.apply_symm_apply]

/-! ### Theorem 3.5: Correspondence of conjucyclic and cyclic codes and weight preservation -/

/-- Theorem 3.5 (Part 1): An $\mathbb{F}_q$-linear code $\mathscr{C} \le \mathbb{F}_{q^2}^n$ is
conjucyclic if and only if $\mathscr{D} = \Psi_\beta(\mathscr{C}) \le \mathbb{F}_q^{2n}$ is a
$q$-ary linear cyclic code. -/
theorem isConjucyclicCode_iff_isCyclicCode {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) :
    IsConjucyclicCode C ↔ IsCyclicCode (C.map (traceFlatEquiv hq2 hβ n).toLinearMap) := by
  let ψ := traceFlatEquiv hq2 hβ n
  simp only [isConjucyclicCode_iff, isCyclicCode_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hC
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨conjucyclicShift Fq Fq2 n v, hC v hv, traceFlatEquiv_conjucyclicShift hq2 hβ n v⟩
  · intro hD v hv
    rcases hD (ψ v) ⟨v, hv, rfl⟩ with ⟨w, hw, hweq⟩
    have hshift : ψ (conjucyclicShift Fq Fq2 n v) = ψ w :=
      (traceFlatEquiv_conjucyclicShift hq2 hβ n v).trans hweq.symm
    exact ψ.injective hshift ▸ hw

/-- Pointwise weight preservation: for every $\vec{v} \in \mathbb{F}_{q^2}^n$,
$w_s(\Psi(\vec{v})) = w_h(\vec{v})$. -/
theorem symplecticWeight_traceInterleaveEquiv {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] [Algebra Fq Fq2]
    (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n : ℕ} (v : Fin n → Fq2) :
    symplecticWeight (traceInterleaveEquiv hq2 hβ n v) = hammingNorm v := by
  rw [symplecticWeight_def, hammingNorm, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk_eq_zero]
  refine not_congr ?_
  constructor
  · rintro ⟨h1, h2⟩
    have hp : traceCoordEquiv hq2 hβ (v i) = (0, 0) := Prod.ext h1 h2
    exact (traceCoordEquiv hq2 hβ).map_eq_zero_iff.mp hp
  · intro h0
    simp [h0]

/-- Theorem 3.5 (Part 2): The minimum Hamming weight $w_h(\mathscr{C})$ of $\mathscr{C}$ equals
the minimum symplectic weight $w_s(\mathscr{D})$ of $\mathscr{D} = \Psi_\beta(\mathscr{C})$. -/
theorem hammingMinDist_eq_symplecticMinWeight {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] [Algebra Fq Fq2]
    (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n : ℕ} (C : Submodule Fq (Fin n → Fq2)) :
    Set.hammingMinDist (C : Set (Fin n → Fq2)) =
      Set.hammingMinDist
        ((fun u : (Fin n → Fq) × (Fin n → Fq) ↦ fun i : Fin n ↦ (u.1 i, u.2 i)) ''
          ((C.map (traceInterleaveEquiv hq2 hβ n).toLinearMap :
              Submodule Fq ((Fin n → Fq) × (Fin n → Fq))) :
            Set ((Fin n → Fq) × (Fin n → Fq)))) := by
  symm
  have himg :
      ((fun u : (Fin n → Fq) × (Fin n → Fq) ↦ fun i : Fin n ↦ (u.1 i, u.2 i)) ''
        ((C.map (traceInterleaveEquiv hq2 hβ n).toLinearMap :
            Submodule Fq ((Fin n → Fq) × (Fin n → Fq))) :
          Set ((Fin n → Fq) × (Fin n → Fq)))) =
      (fun v : Fin n → Fq2 ↦ fun i : Fin n ↦
          ((traceInterleaveEquiv hq2 hβ n v).1 i, (traceInterleaveEquiv hq2 hβ n v).2 i)) ''
        (C : Set (Fin n → Fq2)) := by
    ext w
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨traceInterleaveEquiv hq2 hβ n v, ⟨v, hv, rfl⟩, rfl⟩
  rw [himg]
  apply Set.hammingMinDist_image
  intro x _ y _ _
  have hdiff : hammingDist
      (fun i : Fin n ↦
        ((traceInterleaveEquiv hq2 hβ n x).1 i, (traceInterleaveEquiv hq2 hβ n x).2 i))
      (fun i : Fin n ↦
        ((traceInterleaveEquiv hq2 hβ n y).1 i, (traceInterleaveEquiv hq2 hβ n y).2 i)) =
      symplecticWeight (traceInterleaveEquiv hq2 hβ n (-x + y)) := by
    rw [hammingDist_eq_hammingNorm, symplecticWeight_def]
    congr 1
    ext i <;> simp
  rw [hdiff, symplecticWeight_traceInterleaveEquiv hq2 hβ, hammingDist_eq_hammingNorm]

end VectorTraceIsomorphism

end Papers.arxiv_2007_03963
