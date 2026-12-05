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
public import Papers.arxiv_2011_01951.RelationalObservables
public import Papers.arxiv_2011_01951.InvariantTraces

/-!
# Particle-$i$ Embeddings, Canonical Relational Embedding, and Relational Trace

Formalizes the particle-$i$ invariant embeddings $\tilde\Phi^{(i)}$ (`qrf.tex:992-1024`),
the canonical non-unital `⋆`-algebra embedding $\tilde\Phi_{\mathrm{phys}}$ (`lem_nathomo`,
`projid`, `qrf.tex:1115-1160`), and the relational trace $\mathrm{Trel}_{(M)} =
\Phi_{\mathrm{phys}}^\dagger$ with conditional states (`def_trel`, `trel1`, `thm_trel`,
`eqTrelVersusTr`, `TheConditionalState`, `qrf.tex:1164-1245`).

## Main declarations

* `Papers.arxiv_2011_01951.relAlgEmbed`, `Papers.arxiv_2011_01951.relAlgEmbed_injective`,
  `Papers.arxiv_2011_01951.relAlgEmbed_not_unital`: Lemma 31 (`lem_nathomo`).
* `Papers.arxiv_2011_01951.relTrace`, `Papers.arxiv_2011_01951.relTrace_eq_partialTraceLast`,
  `Papers.arxiv_2011_01951.image_relTrace_physSubalgebra`,
  `Papers.arxiv_2011_01951.trace_relTrace_eq_of_mem_prodPhys`,
  `Papers.arxiv_2011_01951.trace_relTrace_lt_trace_of_not_mem_prodPhys`,
  `Papers.arxiv_2011_01951.trace_relTrace_eq_trace_iff_mem_prodPhys`,
  `Papers.arxiv_2011_01951.relTrace_eq_of_obsEquiv`: Definition 32 and Theorem 33 (`thm_trel`).
* `Papers.arxiv_2011_01951.condRelState`, `Papers.arxiv_2011_01951.theConditionalState`:
  Theorem 34 (`TheConditionalState`).

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:992-1024, 1115-1245`):
  `eqNonInvariantEmbedding`, `eqPsiFigure`,
  `eqAssignOne`, `lem_nathomo`, `projid`, `def_trel`, `trel1`, `thm_trel`, `eqTrelVersusTr`,
  `TheConditionalState`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

private local instance instNeZeroAddLeftRel {n : ℕ} (m : ℕ) [NeZero n] : NeZero (n + m) :=
  ⟨by have := NeZero.ne n; omega⟩

/-! ### Private helpers -/

private theorem symAlgEmbed_eq_of_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) {U V : SystemMat G N} (hU : IsGSystemSymmetry U)
    (hV : IsGSystemSymmetry V) (hUV : U = V) : symAlgEmbed M U hU = symAlgEmbed M V hV := by
  subst hUV; rfl

private theorem physProj_conj_eq_self {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] {A : SystemMat G K} (hA : A ∈ physSubalgebra G K) :
    physProj G K * A * physProj G K = A :=
  (physSuperop_eq_physProj_conj A).symm.trans (physSuperop_eq_self_iff.mpr hA)

private theorem physProj_mul_eq_self_of_mem {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] {A : SystemMat G K} (hA : A ∈ physSubalgebra G K) :
    physProj G K * A = A := by
  nth_rw 1 [← physProj_conj_eq_self hA]
  rw [← mul_assoc, ← mul_assoc, physProj_mul_physProj, physProj_conj_eq_self hA]

private theorem mul_physProj_eq_self_of_mem {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] {A : SystemMat G K} (hA : A ∈ physSubalgebra G K) :
    A * physProj G K = A := by
  nth_rw 1 [← physProj_conj_eq_self hA]
  rw [mul_assoc _ _ (physProj G K), physProj_mul_physProj, physProj_conj_eq_self hA]

private theorem physProj_mul_eq_of_sym {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {U : SystemMat G N} (hU : IsGSystemSymmetry U) :
    physProj G N * U = physProj G N := by
  classical
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, physProj_conjTranspose]
  refine eq_of_toEuclideanLin_charState_eq fun h χ ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_physProj_charState]
  by_cases hχ : χ = 1
  · subst hχ; simpa using mem_physSubspace_iff_forall_symmetry.mp
      (charState_mem_physSubspace h) Uᴴ (isGSystemSymmetry_conjTranspose hU)
  · simp [hχ]

private theorem mul_physProj_eq_of_sym {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {U : SystemMat G N} (hU : IsGSystemSymmetry U) :
    U * physProj G N = physProj G N := by
  simpa [Matrix.conjTranspose_mul, physProj_conjTranspose] using
    congrArg Matrix.conjTranspose (physProj_mul_eq_of_sym (isGSystemSymmetry_conjTranspose hU))

private theorem algProj_conjAction {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {U : SystemMat G N} (hU : IsGSystemSymmetry U) (X : SystemMat G N) :
    algProj G N (conjAction U X) = algProj G N X := by
  rw [algProj_apply, algProj_apply, conjAction_apply_eq]; congr 1
  · rw [show physProj G N * (U * X * Uᴴ) * physProj G N =
        (physProj G N * U) * X * (Uᴴ * physProj G N) by simp only [mul_assoc],
      physProj_mul_eq_of_sym hU, mul_physProj_eq_of_sym (isGSystemSymmetry_conjTranspose hU)]
  · split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun h _ ↦ ?_; congr 2
      have hUstar : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp ((isGSystemSymmetry_def U).mp hU).1
      rw [← Matrix.mul_assoc _ _ Uᴴ, Matrix.trace_mul_comm, ← Matrix.mul_assoc Uᴴ,
        mem_invSubalgebra_iff.mp (algSubalgebra_le_invSubalgebra G N
          (nonTrivSectorProj_mem_algSubalgebra h)) Uᴴ (isGSystemSymmetry_conjTranspose hU),
        Matrix.mul_assoc _ Uᴴ, ← Matrix.mul_assoc Uᴴ, hUstar, one_mul]

private theorem physSuperop_algProj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] (X : SystemMat G K) :
    physSuperop G K (algProj G K X) = physSuperop G K X := by
  rw [physSuperop_eq_physProj_conj, physSuperop_eq_physProj_conj, algProj_apply, mul_add, add_mul,
    show physProj G K * (physProj G K * X * physProj G K) * physProj G K =
        physProj G K * X * physProj G K by
      rw [← mul_assoc (physProj G K), ← mul_assoc (physProj G K), physProj_mul_physProj,
        mul_assoc (physProj G K * X), physProj_mul_physProj],
    show physProj G K * (if Fintype.card G ≤ 1 then 0 else ∑ h : Fin (K - 1) → G,
        (((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h * X).trace) • nonTrivSectorProj h) *
        physProj G K = 0 by
      split_ifs
      · simp
      · rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_eq_zero fun h _ ↦ by
          rw [mul_smul_comm, mul_nonTrivSectorProj_eq_zero_of_mem_physSubalgebra
            (physProj_mem_physSubalgebra G K) h, smul_zero, zero_mul],
    add_zero]

private theorem trace_physSuperop_mul {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {K : ℕ} [NeZero K] (X Y : SystemMat G K) :
    (physSuperop G K X * Y).trace = (X * physSuperop G K Y).trace := by
  rw [physSuperop_eq_physProj_conj, physSuperop_eq_physProj_conj, mul_assoc (physProj G K * X),
    Matrix.trace_mul_comm, ← mul_assoc (physProj G K * Y), Matrix.trace_mul_comm _ X]

private theorem trace_physProj (G : Type*) [CommGroup G] [Fintype G] (K : ℕ) [NeZero K] :
    (physProj G K).trace = (Fintype.card G ^ (K - 1) : ℂ) := by
  rw [physProj_def, Matrix.trace_sum]; simp [trace_ketBra]

private theorem globalTransMat_entry {G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    {K : ℕ} (g : G) (a b : Fin K → G) :
    globalTransMat G K g a b = if a = (fun k ↦ g * b k) then 1 else 0 := by
  have _ := Fintype.ofFinite G
  rw [← configKet_apply (fun k ↦ g * b k) a, ← toEuclideanLin_globalTransMat_configKet,
    show (Matrix.toEuclideanLin (globalTransMat G K g) (configKet b)) a =
        globalTransMat G K g a b by
      change (globalTransMat G K g *ᵥ (configKet b).ofLp) a = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b]
      · simp
      · intro z _ hz; simp [configKet_apply_of_ne hz]
      · simp]

private theorem globalTransMat_add {G : Type*} [CommGroup G] [Finite G]
    (N M : ℕ) (g : G) :
    globalTransMat G (N + M) g = tensorMat (globalTransMat G N g) (globalTransMat G M g) := by
  have _ := Fintype.ofFinite G
  classical
  ext x y; simp only [tensorMat_apply, globalTransMat_entry]
  have hiff : (x = fun k ↦ g * y k) ↔
      (splitConfigEquiv G N M x).1 = (fun i ↦ g * (splitConfigEquiv G N M y).1 i) ∧
      (splitConfigEquiv G N M x).2 = (fun j ↦ g * (splitConfigEquiv G N M y).2 j) := by
    rw [← (splitConfigEquiv G N M).injective.eq_iff, Prod.ext_iff, splitConfigEquiv_apply,
      splitConfigEquiv_apply, splitConfigEquiv_apply]
  by_cases h1 : x = fun k ↦ g * y k
  · obtain ⟨ha, hb⟩ := hiff.mp h1; rw [ha, hb, h1]; simp
  · simp only [h1, ↓reduceIte]; by_cases ha : (splitConfigEquiv G N M x).1 =
      fun i ↦ g * (splitConfigEquiv G N M y).1 i
    · simp [show (splitConfigEquiv G N M x).2 ≠ fun j ↦ g * (splitConfigEquiv G N M y).2 j
        from fun hb ↦ h1 (hiff.mpr ⟨ha, hb⟩)]
    · simp [ha]

/-! ### Part 1: Particle-$i$ Invariant Embedding $\tilde\Phi^{(i)}$ (`qrf.tex:992-1024`) -/

/-- The particle-$i$ invariant embedding $\tilde\Phi^{(i)} := \tilde\Phi^{U_{1 \to i}}$
(`qrf.tex:992`). -/
noncomputable def particleAlgEmbed {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (i : Fin N) :
    algSubalgebra G N →⋆ₐ[ℂ] algSubalgebra G (N + M) :=
  symAlgEmbed M (qrfSymmetry 0 i) (isGSystemSymmetry_qrfSymmetry 0 i)

/-- Defining equality of `particleAlgEmbed`. -/
theorem particleAlgEmbed_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (i : Fin N) :
    particleAlgEmbed (G := G) (N := N) M i =
      symAlgEmbed M (qrfSymmetry 0 i) (isGSystemSymmetry_qrfSymmetry 0 i) := by rfl

/-- At particle `0`, `particleAlgEmbed` coincides with `firstParticleAlgEmbed`. -/
theorem particleAlgEmbed_zero {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) :
    particleAlgEmbed (G := G) (N := N) M 0 = firstParticleAlgEmbed G M := by
  rw [particleAlgEmbed_def, firstParticleAlgEmbed_def]
  exact symAlgEmbed_eq_of_eq M (isGSystemSymmetry_qrfSymmetry 0 0) (isGSystemSymmetry_one G N)
    (by rw [qrfSymmetry_def, show qrfShift (G := G) (N := N) 0 0 = 1 from
      funext fun h ↦ by simp [qrfShift_def], condTransMat_one])

/-- Equation (`eqNonInvariantEmbedding`, `qrf.tex:994`). -/
theorem particleAlgEmbed_algProj_alignOp {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (i : Fin N) (A_sub : SystemMat G (N - 1)) :
    (particleAlgEmbed M i ⟨algProj G N (alignOp i A_sub), algProj_mem_algSubalgebra _⟩).1 =
      algProj G (N + M) (tensorMat (alignOp i A_sub) 1) := by
  let B_sub := qrfTransform (G := G) i 0 * A_sub * qrfTransform (G := G) 0 i
  have hconj : conjAction (qrfSymmetry (G := G) 0 i) (alignOp 0 B_sub) = alignOp i A_sub := by
    rw [conjAction_qrfSymmetry_alignOp]; congr 1; simp only [B_sub, mul_assoc]
    rw [← mul_assoc (qrfTransform 0 i), qrfTransform_mul, qrfTransform_self, one_mul, mul_one]
  have hsub : (⟨algProj G N (alignOp i A_sub), algProj_mem_algSubalgebra _⟩ :
      algSubalgebra G N) = ⟨algProj G N (alignOp 0 B_sub), algProj_mem_algSubalgebra _⟩ :=
    Subtype.ext (by
      dsimp only; rw [← hconj, algProj_conjAction (isGSystemSymmetry_qrfSymmetry 0 i)])
  rw [hsub, particleAlgEmbed_def, symAlgEmbed_algProj_alignOp_zero, hconj]

/-- Explicit action of $\tilde\Phi^{(i)}$ on $|\mathbf{h};\mathbf{1}\rangle\langle\mathbf{j};
\mathbf{1}|$ (`qrf.tex:999`). -/
theorem particleAlgEmbed_ketBra_charState {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (i : Fin N) (h j : Fin (N - 1) → G) :
    (particleAlgEmbed M i
      ⟨ketBra (charState h 1) (charState j 1), ketBra_charState_mem_algSubalgebra h j⟩).1 =
      ∑ g : Fin M → G, ketBra (charState (appendRel h g) 1)
        (charState (appendRel j (fun m ↦ (relCoord h i)⁻¹ * relCoord j i * g m)) 1) := by
  rw [particleAlgEmbed_def, symAlgEmbed_ketBra_charState]
  simp_rw [show ∀ x : Fin (N - 1) → G,
      (symCondFun (isGSystemSymmetry_qrfSymmetry (G := G) 0 i) x)⁻¹ = relCoord x i from
    fun x ↦ by rw [symCondFun_eq_of_condTransMat _ (qrfSymmetry_def 0 i), qrfShift_def,
      relCoord_zero, mul_one, inv_inv]]
  refine (Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin M ↦ Equiv.mulLeft (relCoord h i)⁻¹)
    fun g ↦ ketBra (charState (appendRel h (fun m ↦ relCoord h i * g m)) 1)
      (charState (appendRel j (fun m ↦ relCoord j i * g m)) 1)).symm.trans ?_
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 2
  · congr 1; ext m; simp [Equiv.mulLeft]
  · congr 1; ext m; simp [Equiv.mulLeft]; ac_rfl

/-- Cyclic group illustration (`eqPsiFigure`, `eqAssignOne`, `qrf.tex:1003-1023`). -/
theorem particleAlgEmbed_cyclic_example {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    let G := Multiplicative (ZMod n)
    let h : Fin 1 → G := fun _ ↦ Multiplicative.ofAdd 1
    let j : Fin 1 → G := fun _ ↦ Multiplicative.ofAdd 2
    let op : algSubalgebra G 2 := ⟨ketBra (charState h 1) (charState j 1),
      ketBra_charState_mem_algSubalgebra (G := G) (N := 2) h j⟩
    (particleAlgEmbed (1 : ℕ) (0 : Fin 2) op).1 =
      ∑ g : Fin 1 → G, ketBra (charState (appendRel h g) 1) (charState (appendRel j g) 1) ∧
    (particleAlgEmbed (1 : ℕ) (1 : Fin 2) op).1 = ∑ g : Fin 1 → G,
      ketBra (charState (appendRel h g) 1)
        (charState (appendRel j (fun m ↦ Multiplicative.ofAdd 1 * g m)) 1) ∧
    (fun m : Fin 1 ↦ Multiplicative.ofAdd (1 : ZMod n) *
      (fun _ ↦ Multiplicative.ofAdd (4 : ZMod n)) m) =
      (fun _ ↦ Multiplicative.ofAdd (5 : ZMod n)) ∧
    particleAlgEmbed (G := G) (N := 2) (1 : ℕ) (0 : Fin 2) ≠
      particleAlgEmbed (G := G) (N := 2) (1 : ℕ) (1 : Fin 2) := by
  intro G h j op
  have h1 : (particleAlgEmbed (1 : ℕ) (0 : Fin 2) op).1 =
      ∑ g : Fin 1 → G, ketBra (charState (appendRel h g) 1) (charState (appendRel j g) 1) := by
    simpa [op] using particleAlgEmbed_ketBra_charState (G := G) 1 (0 : Fin 2) h j
  have h2 : (particleAlgEmbed (1 : ℕ) (1 : Fin 2) op).1 = ∑ g : Fin 1 → G,
      ketBra (charState (appendRel h g) 1)
        (charState (appendRel j (fun m ↦ Multiplicative.ofAdd 1 * g m)) 1) := by
    simpa [op, show (relCoord h (1 : Fin 2))⁻¹ * relCoord j (1 : Fin 2) =
        Multiplicative.ofAdd (1 : ZMod n) by
      rw [show (1 : Fin 2) = ⟨(0 : Fin 1).val + 1, by omega⟩ from rfl,
        relCoord_succ, relCoord_succ]
      dsimp only [h, j]; rw [inv_mul_eq_iff_eq_mul, ← ofAdd_add]; norm_num] using
      particleAlgEmbed_ketBra_charState (G := G) 1 (1 : Fin 2) h j
  refine ⟨h1, h2, by ext m; simp [← ofAdd_add]; norm_num, fun heq ↦ ?_⟩
  let g₀ : Fin 1 → G := fun _ ↦ Multiplicative.ofAdd (4 : ZMod n)
  let c (x g : Fin 1 → G) : SystemSpace G (2 + 1) := charState (appendRel x g) 1
  have hmat := congrArg (fun Φ : algSubalgebra G 2 →⋆ₐ[ℂ] algSubalgebra G (2 + 1) ↦
    ⟪c h g₀, Matrix.toEuclideanLin (Φ op).1 (c j g₀)⟫_ℂ) heq
  rw [h1, h2] at hmat
  simp only [c, map_sum, LinearMap.sum_apply, inner_sum, toEuclideanLin_ketBra, inner_smul_right]
    at hmat
  have hlhs : ∑ g : Fin 1 → G, ⟪c j g, c j g₀⟫_ℂ * ⟪c h g₀, c h g⟫_ℂ = 1 := by
    rw [Finset.sum_eq_single g₀ (fun g _ hg ↦ by
      simp [c, inner_charState_of_ne (Or.inl fun hc ↦ hg (appendRel_eq_iff.mp hc).2)]) (by simp)]
    simp [c]
  have hrhs : ∑ g : Fin 1 → G,
      ⟪c j (fun m ↦ Multiplicative.ofAdd 1 * g m), c j g₀⟫_ℂ * ⟪c h g₀, c h g⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    by_cases hg : g = g₀
    · subst hg
      have hne : appendRel (N := 2) (M := 1) j (fun m ↦ Multiplicative.ofAdd 1 * g₀ m) ≠
          appendRel (N := 2) (M := 1) j g₀ := by
        intro hc
        have h0 : Multiplicative.ofAdd (1 : ZMod n) * g₀ 0 = g₀ 0 :=
          congrFun ((appendRel_eq_iff (N := 2) (M := 1)).mp hc).2 0
        have hv := congrArg (fun x : G ↦ ZMod.val (Multiplicative.toAdd x))
          (mul_right_cancel (h0.trans (one_mul (g₀ 0)).symm))
        change ZMod.val (1 : ZMod n) = ZMod.val (0 : ZMod n) at hv
        rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
        omega
      simp [c, inner_charState_of_ne (Or.inl hne)]
    · simp [c, inner_charState_of_ne (Or.inl fun hc ↦ hg (appendRel_eq_iff.mp hc).2.symm)]
  rw [hlhs, hrhs] at hmat; exact one_ne_zero hmat

/-! ### Part 2: Canonical Relational Embedding $\tilde\Phi_{\mathrm{phys}}$ (`lem_nathomo`) -/

/-- Projector absorption identity (`projid`, `qrf.tex:1136`). -/
theorem physProj_tensor_one_mul_physProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] :
    tensorMat (physProj G N) (1 : SystemMat G M) * physProj G (N + M) =
      tensorMat (physProj G N) (physProj G M) := by
  rw [← physAvgGlobal_eq_physProj G N, ← physAvgGlobal_eq_physProj G M,
    ← physAvgGlobal_eq_physProj G (N + M), physAvgGlobal_def, physAvgGlobal_def, physAvgGlobal_def,
    show tensorMat (((Fintype.card G : ℂ)⁻¹) • ∑ g₁ : G, globalTransMat G N g₁)
        (1 : SystemMat G M) = ((Fintype.card G : ℂ)⁻¹) • ∑ g₁ : G,
          tensorMat (globalTransMat G N g₁) 1 by
      rw [← tensorRightOne_apply, map_smul, map_sum]; simp_rw [tensorRightOne_apply],
    Finset.sum_congr rfl fun g₂ _ ↦ globalTransMat_add N M g₂,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, tensorMat_mul_tensorMat, one_mul, ← globalTransMat_mul]
  rw [show (∑ g₁ : G, ∑ g₂ : G, tensorMat (globalTransMat G N (g₁ * g₂)) (globalTransMat G M g₂)) =
      ∑ g' : G, ∑ g₂ : G, tensorMat (globalTransMat G N g') (globalTransMat G M g₂) by
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun g₂ _ ↦ ?_).trans Finset.sum_comm
    exact Equiv.sum_comp (Equiv.mulRight g₂) fun g' ↦
      tensorMat (globalTransMat G N g') (globalTransMat G M g₂)]
  ext x y; simp only [Matrix.smul_apply, Matrix.sum_apply, tensorMat_apply, smul_eq_mul,
    ← Finset.sum_mul_sum]; ring

/-- Adjoint projector absorption identity (`projid`, `qrf.tex:1136`). -/
theorem physProj_mul_tensor_one_physProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] :
    physProj G (N + M) * tensorMat (physProj G N) (1 : SystemMat G M) =
      tensorMat (physProj G N) (physProj G M) := by
  simpa [Matrix.conjTranspose_mul, physProj_conjTranspose, tensorMat_conjTranspose] using
    congrArg Matrix.conjTranspose (physProj_tensor_one_mul_physProj G N M)

/-- The tensor product of relational operators lies in $\mathcal{A}_{\mathrm{phys}}^{(N+M)}$. -/
theorem tensorMat_mem_physSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] {A : SystemMat G N} {B : SystemMat G M}
    (hA : A ∈ physSubalgebra G N) (hB : B ∈ physSubalgebra G M) :
    tensorMat A B ∈ physSubalgebra G (N + M) := by
  rw [← physSuperop_eq_self_iff, physSuperop_eq_physProj_conj]
  nth_rw 1 [show tensorMat A B = tensorMat (physProj G N) (physProj G M) * tensorMat A B *
      tensorMat (physProj G N) (physProj G M) by
    simp only [tensorMat_mul_tensorMat, physProj_conj_eq_self hA, physProj_conj_eq_self hB]]
  rw [← mul_assoc (physProj G (N + M)), ← mul_assoc (physProj G (N + M)),
    ← physProj_mul_tensor_one_physProj, ← mul_assoc (physProj G (N + M)) (physProj G (N + M)),
    physProj_mul_physProj, physProj_mul_tensor_one_physProj,
    mul_assoc _ _ (physProj G (N + M)), ← physProj_tensor_one_mul_physProj,
    mul_assoc _ (physProj G (N + M)) (physProj G (N + M)), physProj_mul_physProj,
    physProj_tensor_one_mul_physProj, tensorMat_mul_tensorMat, tensorMat_mul_tensorMat,
    physProj_conj_eq_self hA, physProj_conj_eq_self hB]

private theorem physSuperop_tensorMat_one_of_mem {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N M : ℕ} [NeZero N] [NeZero M] {A : SystemMat G N}
    (hA : A ∈ physSubalgebra G N) :
    physSuperop G (N + M) (tensorMat A 1) = tensorMat A (physProj G M) := by
  rw [physSuperop_eq_physProj_conj]
  nth_rw 1 [show tensorMat A (1 : SystemMat G M) =
      tensorMat (physProj G N) 1 * tensorMat A 1 * tensorMat (physProj G N) 1 by
    simp only [tensorMat_mul_tensorMat, physProj_conj_eq_self hA, mul_one]]
  rw [← mul_assoc (physProj G (N + M)), ← mul_assoc (physProj G (N + M)),
    physProj_mul_tensor_one_physProj, mul_assoc _ _ (physProj G (N + M)),
    physProj_tensor_one_mul_physProj, tensorMat_mul_tensorMat, tensorMat_mul_tensorMat,
    physProj_conj_eq_self hA, mul_one, physProj_mul_physProj]

/-- Canonical non-unital `⋆`-algebra embedding $\tilde\Phi_{\mathrm{phys}} :
\mathcal{A}_{\mathrm{phys}}^{(N)} \to^\star \mathcal{A}_{\mathrm{phys}}^{(N+M)}$
(`lem_nathomo`, `qrf.tex:1116`). -/
noncomputable def relAlgEmbed (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] :
    physSubalgebra G N →⋆ₙₐ[ℂ] physSubalgebra G (N + M) where
  toFun A := ⟨physSuperop G (N + M) (tensorMat A.1 1), physSuperop_mem_physSubalgebra _⟩
  map_zero' := Subtype.ext (by simp only [ZeroMemClass.coe_zero, ← tensorRightOne_apply, map_zero])
  map_add' A B := Subtype.ext (by
    change physSuperop G (N + M) (tensorMat (A.1 + B.1) 1) =
      physSuperop G (N + M) (tensorMat A.1 1) + physSuperop G (N + M) (tensorMat B.1 1)
    simp only [← tensorRightOne_apply, map_add])
  map_smul' c A := Subtype.ext (by
    change physSuperop G (N + M) (tensorMat (c • A.1) 1) =
      c • physSuperop G (N + M) (tensorMat A.1 1)
    simp only [← tensorRightOne_apply, map_smul])
  map_mul' A B := Subtype.ext (by
    change physSuperop G (N + M) (tensorMat (A.1 * B.1) 1) =
      physSuperop G (N + M) (tensorMat A.1 1) * physSuperop G (N + M) (tensorMat B.1 1)
    rw [physSuperop_tensorMat_one_of_mem (mul_mem A.2 B.2), physSuperop_tensorMat_one_of_mem A.2,
      physSuperop_tensorMat_one_of_mem B.2, tensorMat_mul_tensorMat, physProj_mul_physProj])
  map_star' A := Subtype.ext (by
    change physSuperop G (N + M) (tensorMat A.1ᴴ 1) =
      (physSuperop G (N + M) (tensorMat A.1 1))ᴴ
    rw [physSuperop_tensorMat_one_of_mem (show A.1ᴴ ∈ physSubalgebra G N from star_mem A.2),
      physSuperop_tensorMat_one_of_mem A.2, tensorMat_conjTranspose, physProj_conjTranspose])

/-- Defining formula for `relAlgEmbed`. -/
theorem relAlgEmbed_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (A : physSubalgebra G N) :
    (relAlgEmbed G N M A).1 = physSuperop G (N + M) (tensorMat A.1 1) := by rfl

/-- Simplified formula $\tilde\Phi_{\mathrm{phys}}(A) = A \otimes \Pi_{\mathrm{phys}}^{(M)}$
(`lem_nathomo`, `qrf.tex:1122`). -/
theorem relAlgEmbed_eq_tensorMat {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] (A : physSubalgebra G N) :
    (relAlgEmbed G N M A).1 = tensorMat A.1 (physProj G M) :=
  physSuperop_tensorMat_one_of_mem A.2

/-- The canonical relational embedding $\tilde\Phi_{\mathrm{phys}}$ is injective. -/
theorem relAlgEmbed_injective (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] : Function.Injective (relAlgEmbed G N M) := by
  intro A B h
  have hmat := congrArg (fun Z : physSubalgebra G (N + M) ↦ partialTraceLast G N M Z.1) h
  rw [relAlgEmbed_eq_tensorMat, relAlgEmbed_eq_tensorMat, partialTraceLast_tensorMat,
    partialTraceLast_tensorMat, trace_physProj G M] at hmat
  exact Subtype.ext (smul_right_injective (SystemMat G N)
    (by norm_cast; exact pow_ne_zero _ Fintype.card_ne_zero) hmat)

/-- Action of $\tilde\Phi_{\mathrm{phys}}$ on $\Pi_{\mathrm{phys}}^{(N)}$. -/
theorem relAlgEmbed_physProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] :
    (relAlgEmbed G N M ⟨physProj G N, physProj_mem_physSubalgebra G N⟩).1 =
      tensorMat (physProj G N) (physProj G M) :=
  relAlgEmbed_eq_tensorMat ⟨physProj G N, physProj_mem_physSubalgebra G N⟩

/-- Non-unitality of $\tilde\Phi_{\mathrm{phys}}$ (`lem_nathomo`, `qrf.tex:1143`). -/
theorem relAlgEmbed_not_unital (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] (N M : ℕ) [NeZero N] [NeZero M] :
    (relAlgEmbed G N M ⟨physProj G N, physProj_mem_physSubalgebra G N⟩).1 ≠
      physProj G (N + M) := by
  intro heq; have htr := congrArg Matrix.trace heq
  have hN := NeZero.pos N; have hM := NeZero.pos M
  rw [relAlgEmbed_physProj, trace_tensorMat, trace_physProj, trace_physProj, trace_physProj,
    show (Fintype.card G ^ (N - 1) : ℂ) * (Fintype.card G ^ (M - 1) : ℂ) =
      Fintype.card G ^ (N + M - 2) by
        norm_cast; rw [← pow_add, show N - 1 + (M - 1) = N + M - 2 by omega]] at htr
  exact (Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)).ne
    (show Fintype.card G ^ (N + M - 2) = Fintype.card G ^ (N + M - 1) by exact_mod_cast htr)

/-- Coherent averaging formula for $\tilde\Phi_{\mathrm{phys}}$ on relational basis operators
(`qrf.tex:1147`). -/
theorem relAlgEmbed_ketBra_charState {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] (h j : Fin (N - 1) → G) :
    (relAlgEmbed G N M
      ⟨ketBra (charState h 1) (charState j 1), ketBra_charState_mem_physSubalgebra h j⟩).1 =
      ((Fintype.card G : ℂ)⁻¹) • ∑ a : G, ∑ g : Fin M → G,
        ketBra (charState (appendRel h g) 1)
          (charState (appendRel j (fun m ↦ a * g m)) 1) := by
  rw [relAlgEmbed_def, ← physSuperop_algProj, ← naiveAlgMap_def, naiveAlgMap_ketBra_charState,
    map_add, physSuperop_eq_self_iff.mpr (SMulMemClass.smul_mem _
      (sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ ketBra_charState_mem_physSubalgebra _ _)),
    show physSuperop G (N + M) (if h = j then ((Fintype.card G : ℂ)⁻¹) •
        ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g) else 0) = 0 by
      split_ifs
      · rw [physSuperop_eq_physProj_conj, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
          Finset.sum_mul, Finset.sum_eq_zero fun g _ ↦ by
            rw [mul_nonTrivSectorProj_eq_zero_of_mem_physSubalgebra
              (physProj_mem_physSubalgebra G (N + M)), zero_mul], smul_zero]
      · simp, add_zero]

/-! ### Part 3: Relational Trace $\mathrm{Trel}_{(M)}$ (`qrf.tex:1159-1245`) -/

/-- The tensor-product relational subspace $\mathcal{H}_{\mathrm{phys}}^{(N \otimes M)}$
(`qrf.tex:1159`). -/
noncomputable def prodPhysSubspace (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) : Submodule ℂ (SystemSpace G (N + M)) :=
  LinearMap.range (Matrix.toEuclideanLin (tensorMat (physProj G N) (physProj G M)))

/-- Defining equality of `prodPhysSubspace`. -/
theorem prodPhysSubspace_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (N M : ℕ) :
    prodPhysSubspace G N M =
      LinearMap.range (Matrix.toEuclideanLin (tensorMat (physProj G N) (physProj G M))) := by rfl

/-- The subalgebra of operators supported on $\mathcal{H}_{\mathrm{phys}}^{(N \otimes M)}$. -/
noncomputable def prodPhysSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) : NonUnitalStarSubalgebra ℂ (SystemMat G (N + M)) where
  carrier := {A : SystemMat G (N + M) |
    (∀ ψ : SystemSpace G (N + M), Matrix.toEuclideanLin A ψ ∈ prodPhysSubspace G N M) ∧
    (∀ ψ ∈ (prodPhysSubspace G N M)ᗮ, Matrix.toEuclideanLin A ψ = 0)}
  mul_mem' {A B} hA hB := ⟨fun ψ ↦ by rw [toEuclideanLin_mul_apply]; exact hA.1 _,
    fun ψ hψ ↦ by rw [toEuclideanLin_mul_apply, hB.2 ψ hψ, map_zero]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {A B} hA hB := ⟨fun ψ ↦ by
      rw [map_add, LinearMap.add_apply]; exact add_mem (hA.1 ψ) (hB.1 ψ),
    fun ψ hψ ↦ by rw [map_add, LinearMap.add_apply, hA.2 ψ hψ, hB.2 ψ hψ, add_zero]⟩
  smul_mem' c {A} hA := ⟨fun ψ ↦ by
      rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hA.1 ψ),
    fun ψ hψ ↦ by rw [map_smul, LinearMap.smul_apply, hA.2 ψ hψ, smul_zero]⟩
  star_mem' {A} hA := by
    change (∀ ψ, Matrix.toEuclideanLin Aᴴ ψ ∈ prodPhysSubspace G N M) ∧
      ∀ ψ ∈ (prodPhysSubspace G N M)ᗮ, Matrix.toEuclideanLin Aᴴ ψ = 0
    refine ⟨fun ψ ↦ ?_, fun ψ hψ ↦ ext_inner_left ℂ fun φ ↦ ?_⟩
    · rw [← Submodule.orthogonal_orthogonal (prodPhysSubspace G N M)]
      refine (Submodule.mem_orthogonal _ _).mpr fun φ hφ ↦ ?_
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        hA.2 φ hφ, inner_zero_left]
    · rw [inner_zero_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal _ _).mp hψ _ (hA.1 φ)

/-- Membership characterization for `prodPhysSubalgebra`. -/
@[simp]
theorem mem_prodPhysSubalgebra_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} {A : SystemMat G (N + M)} :
    A ∈ prodPhysSubalgebra G N M ↔
      (∀ ψ : SystemSpace G (N + M), Matrix.toEuclideanLin A ψ ∈ prodPhysSubspace G N M) ∧
      (∀ ψ ∈ (prodPhysSubspace G N M)ᗮ, Matrix.toEuclideanLin A ψ = 0) := by rfl

/-- The extended embedding $\Phi_{\mathrm{phys}} := \tilde\Phi_{\mathrm{phys}} \circ
\hat\Pi_{\mathrm{phys}}^{(N)}$ (`def_trel`, `qrf.tex:1165`). -/
noncomputable def relEmbedFull (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] :
    SystemMat G N →ₗ[ℂ] SystemMat G (N + M) where
  toFun X := (relAlgEmbed G N M ⟨physSuperop G N X, physSuperop_mem_physSubalgebra X⟩).1
  map_add' X Y := by
    have h : (⟨physSuperop G N (X + Y), physSuperop_mem_physSubalgebra (X + Y)⟩ :
        physSubalgebra G N) =
        ⟨physSuperop G N X, physSuperop_mem_physSubalgebra X⟩ +
          ⟨physSuperop G N Y, physSuperop_mem_physSubalgebra Y⟩ :=
      Subtype.ext (map_add (physSuperop G N) X Y)
    rw [h, map_add]; rfl
  map_smul' c X := by
    have h : (⟨physSuperop G N (c • X), physSuperop_mem_physSubalgebra (c • X)⟩ :
        physSubalgebra G N) =
        c • ⟨physSuperop G N X, physSuperop_mem_physSubalgebra X⟩ :=
      Subtype.ext (map_smul (physSuperop G N) c X)
    rw [h, map_smul]; rfl

/-- Evaluation of `relEmbedFull`. -/
@[simp]
theorem relEmbedFull_apply (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (X : SystemMat G N) :
    relEmbedFull G N M X = tensorMat (physSuperop G N X) (physProj G M) :=
  relAlgEmbed_eq_tensorMat ⟨physSuperop G N X, physSuperop_mem_physSubalgebra X⟩

/-- Agreement of `relEmbedFull` with
$\tilde\Phi_{\mathrm{phys}} \circ \hat\Pi_{\mathrm{phys}}^{(N)}$. -/
theorem relEmbedFull_eq_relAlgEmbed (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (X : SystemMat G N) :
    relEmbedFull G N M X =
      (relAlgEmbed G N M ⟨physSuperop G N X, physSuperop_mem_physSubalgebra X⟩).1 := by rfl

/-- `relEmbedFull` maps into $\mathcal{A}_{\mathrm{phys}}^{(N+M)}$. -/
theorem relEmbedFull_mem_physSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (X : SystemMat G N) :
    relEmbedFull G N M X ∈ physSubalgebra G (N + M) := by
  rw [relEmbedFull_apply]
  exact tensorMat_mem_physSubalgebra (physSuperop_mem_physSubalgebra X)
    (physProj_mem_physSubalgebra G M)

/-- `relEmbedFull` commutes with Hermitian conjugation. -/
theorem relEmbedFull_conjTranspose (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (X : SystemMat G N) :
    relEmbedFull G N M Xᴴ = (relEmbedFull G N M X)ᴴ := by
  rw [relEmbedFull_apply, relEmbedFull_apply, physSuperop_eq_physProj_conj,
    physSuperop_eq_physProj_conj]
  simp [Matrix.conjTranspose_mul, mul_assoc]

/-- The relational trace $\mathrm{Trel}_{(M)} := \Phi_{\mathrm{phys}}^\dagger$ (`def_trel`,
`qrf.tex:1165`). -/
noncomputable def relTrace (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] : SystemMat G (N + M) →ₗ[ℂ] SystemMat G N :=
  hsAdjoint (relEmbedFull G N M)

/-- Defining equality of `relTrace`. -/
theorem relTrace_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] : relTrace G N M = hsAdjoint (relEmbedFull G N M) := by rfl

/-- Defining duality of `relTrace` (`def_trel`, `qrf.tex:1167`). -/
theorem trace_mul_relTrace (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (A : SystemMat G N) (ρ : SystemMat G (N + M)) :
    (relEmbedFull G N M A * ρ).trace = (A * relTrace G N M ρ).trace :=
  trace_mul_hsAdjoint (relEmbedFull G N M) (relEmbedFull_conjTranspose G N M) A ρ

/-- Uniqueness of `relTrace` from the defining trace pairing (`def_trel`). -/
theorem eq_relTrace_of_forall_trace_mul (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (Ψ : SystemMat G (N + M) →ₗ[ℂ] SystemMat G N)
    (h : ∀ (A : SystemMat G N) (ρ : SystemMat G (N + M)),
      (relEmbedFull G N M A * ρ).trace = (A * Ψ ρ).trace) : Ψ = relTrace G N M :=
  eq_hsAdjoint_of_forall_trace_mul (relEmbedFull G N M) (relEmbedFull_conjTranspose G N M) Ψ h

/-- Equation (`trel1`, `qrf.tex:1175`). -/
theorem trace_relEmbedFull_mul_physSuperop (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (A : SystemMat G N) (ρ : SystemMat G (N + M)) :
    (relEmbedFull G N M A * ρ).trace =
      (relEmbedFull G N M A * physSuperop G (N + M) ρ).trace := by
  conv_lhs =>
    rw [← physSuperop_eq_self_iff.mpr (relEmbedFull_mem_physSubalgebra G N M A),
      trace_physSuperop_mul]

/-- Theorem 33 (`thm_trel`, `qrf.tex:1182`): explicit formula for
$\mathrm{Trel}_{(M)}(\rho)$. -/
theorem relTrace_eq_partialTraceLast (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (ρ : SystemMat G (N + M)) :
    relTrace G N M ρ = partialTraceLast G N M
      (tensorMat (physProj G N) (physProj G M) * ρ * tensorMat (physProj G N) (physProj G M)) := by
  refine eq_of_forall_hsInner_left fun A ↦ ?_
  rw [hsInner_def, ← trace_mul_relTrace, relEmbedFull_apply, physSuperop_eq_physProj_conj]
  let P := tensorMat (physProj G N) (physProj G M)
  rw [show tensorMat (physProj G N * Aᴴ * physProj G N) (physProj G M) =
        P * tensorMat Aᴴ 1 * P by
      simp only [P, tensorMat_mul_tensorMat, mul_one, physProj_mul_physProj],
    Matrix.mul_assoc (P * tensorMat Aᴴ 1), Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ (tensorMat Aᴴ 1), ← trace_partialTraceLast,
    partialTraceLast_tensorMat_one_mul, hsInner_def]

/-- `relTrace` commutes with Hermitian conjugation. -/
@[simp]
theorem relTrace_conjTranspose (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (ρ : SystemMat G (N + M)) :
    relTrace G N M ρᴴ = (relTrace G N M ρ)ᴴ :=
  (hsAdjoint_conjTranspose (relEmbedFull G N M) (relEmbedFull_conjTranspose G N M) ρ).symm

/-- `relTrace` preserves positive semidefiniteness. -/
theorem posSemidef_relTrace {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] {ρ : SystemMat G (N + M)} (hρ : ρ.PosSemidef) :
    (relTrace G N M ρ).PosSemidef := by
  rw [relTrace_eq_partialTraceLast]
  let P := tensorMat (physProj G N) (physProj G M)
  exact posSemidef_partialTraceLast (by
    simpa only [P, tensorMat_conjTranspose, physProj_conjTranspose] using
      hρ.mul_mul_conjTranspose_same P)

/-- `relTrace` maps every operator into $\mathcal{A}_{\mathrm{phys}}^{(N)}$. -/
theorem relTrace_mem_physSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (ρ : SystemMat G (N + M)) :
    relTrace G N M ρ ∈ physSubalgebra G N := by
  rw [relTrace_eq_partialTraceLast,
    show tensorMat (physProj G N) (physProj G M) * ρ * tensorMat (physProj G N) (physProj G M) =
        tensorMat (physProj G N) 1 * ((tensorMat 1 (physProj G M) * ρ *
          tensorMat 1 (physProj G M)) * tensorMat (physProj G N) 1) by
      nth_rw 1 [show tensorMat (physProj G N) (physProj G M) =
        tensorMat (physProj G N) 1 * tensorMat 1 (physProj G M) by
        rw [tensorMat_mul_tensorMat, mul_one, one_mul]]
      nth_rw 1 [show tensorMat (physProj G N) (physProj G M) =
        tensorMat 1 (physProj G M) * tensorMat (physProj G N) 1 by
        rw [tensorMat_mul_tensorMat, one_mul, mul_one]]
      simp only [Matrix.mul_assoc],
    partialTraceLast_tensorMat_one_mul, partialTraceLast_mul_tensorMat_one,
    ← mul_assoc, ← physSuperop_eq_physProj_conj]
  exact physSuperop_mem_physSubalgebra _

/-- $\mathrm{Trel}_{(M)}(A \otimes \mathbf{1}^{(M)}) = |\mathcal{G}|^{M-1} A$ for
$A \in \mathcal{A}_{\mathrm{phys}}^{(N)}$. -/
theorem relTrace_tensorMat_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] {A : SystemMat G N} (hA : A ∈ physSubalgebra G N) :
    relTrace G N M (tensorMat A 1) = (Fintype.card G ^ (M - 1) : ℂ) • A := by
  rw [relTrace_eq_partialTraceLast, tensorMat_mul_tensorMat, tensorMat_mul_tensorMat,
    physProj_conj_eq_self hA, mul_one, physProj_mul_physProj, partialTraceLast_tensorMat,
    trace_physProj]

/-- Surjectivity of $\mathrm{Trel}_{(M)}$ onto $\mathcal{A}_{\mathrm{phys}}^{(N)}$ (`thm_trel`). -/
theorem image_relTrace_physSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] :
    Set.image (relTrace G N M) (physSubalgebra G (N + M) : Set (SystemMat G (N + M))) =
      (physSubalgebra G N : Set (SystemMat G N)) := by
  ext A; refine ⟨fun ⟨B, _, hBA⟩ ↦ hBA ▸ relTrace_mem_physSubalgebra G N M B, fun hA ↦ ?_⟩
  have hpow : (Fintype.card G ^ (M - 1) : ℂ) ≠ 0 := by
    norm_cast; exact pow_ne_zero _ Fintype.card_ne_zero
  refine ⟨((Fintype.card G ^ (M - 1) : ℂ)⁻¹) • tensorMat A (physProj G M),
    SMulMemClass.smul_mem _ (tensorMat_mem_physSubalgebra hA (physProj_mem_physSubalgebra G M)), ?_⟩
  rw [map_smul, relTrace_eq_partialTraceLast, tensorMat_mul_tensorMat, tensorMat_mul_tensorMat,
    physProj_conj_eq_self hA, physProj_mul_physProj, physProj_mul_physProj,
    partialTraceLast_tensorMat, trace_physProj, smul_smul, inv_mul_cancel₀ hpow, one_smul]

/-- Trace of $\mathrm{Trel}_{(M)}(\rho)$. -/
theorem trace_relTrace_eq (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (ρ : SystemMat G (N + M)) :
    (relTrace G N M ρ).trace = (tensorMat (physProj G N) (physProj G M) * ρ).trace := by
  rw [← one_mul (relTrace G N M ρ), ← trace_mul_relTrace,
    show relEmbedFull G N M 1 = tensorMat (physProj G N) (physProj G M) by
      rw [relEmbedFull_apply, physSuperop_eq_physProj_conj, mul_one, physProj_mul_physProj]]

/-- $\mathrm{Trel}_{(M)}$ is trace-preserving on $\mathcal{A}_{\mathrm{phys}}^{(N \otimes M)}$. -/
theorem trace_relTrace_eq_of_mem_prodPhys {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] {ρ : SystemMat G (N + M)}
    (hρ : ρ ∈ prodPhysSubalgebra G N M) : (relTrace G N M ρ).trace = ρ.trace := by
  rw [trace_relTrace_eq, show tensorMat (physProj G N) (physProj G M) * ρ = ρ from
    Matrix.toEuclideanLin.injective (LinearMap.ext fun ψ ↦ by
      rcases (mem_prodPhysSubalgebra_iff.mp hρ).1 ψ with ⟨η, hη⟩
      rw [toEuclideanLin_mul_apply, ← hη, ← toEuclideanLin_mul_apply, tensorMat_mul_tensorMat,
        physProj_mul_physProj, physProj_mul_physProj])]

private theorem trace_mul_proj_nonneg {ι : Type*} [Fintype ι] {ρ P : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hPh : Pᴴ = P) (hP2 : P * P = P) : 0 ≤ (ρ * P).trace := by
  rw [show P = Pᴴ * P by rw [hPh, hP2], ← Matrix.mul_assoc ρ Pᴴ P,
    Matrix.trace_mul_comm (ρ * Pᴴ) P, ← Matrix.mul_assoc]
  exact (hρ.mul_mul_conjTranspose_same P).trace_nonneg

/-- Trace-decreasing bounds for $\mathrm{Trel}_{(M)}$ (`qrf.tex:1226-1229`). -/
theorem trace_relTrace_le_trace (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] {ρ : SystemMat G (N + M)} (hρ : ρ.PosSemidef) :
    0 ≤ (relTrace G N M ρ).trace.re ∧
    (relTrace G N M ρ).trace.re ≤ (ρ * physProj G (N + M)).trace.re ∧
    (relTrace G N M ρ).trace.re ≤ ρ.trace.re ∧
    (relTrace G N M ρ).trace.im = 0 := by
  rcases Complex.nonneg_iff.mp (posSemidef_relTrace hρ).trace_nonneg with ⟨hre, him⟩
  let P := tensorMat (physProj G N) (physProj G M); let Q := physProj G (N + M)
  have ⟨hP2, hPh⟩ : P * P = P ∧ Pᴴ = P :=
    ⟨by simp only [P, tensorMat_mul_tensorMat, physProj_mul_physProj],
      by simp only [P, tensorMat_conjTranspose, physProj_conjTranspose]⟩
  have hQ2 : Q * Q = Q := physProj_mul_physProj G (N + M)
  have hQh : Qᴴ = Q := physProj_conjTranspose G (N + M)
  have hQP : Q * P = P := by
    simp only [P, Q, ← physProj_mul_tensor_one_physProj, ← mul_assoc, physProj_mul_physProj]
  have hPQ : P * Q = P := by
    simp only [P, Q, ← physProj_tensor_one_mul_physProj, mul_assoc, physProj_mul_physProj]
  have hQPdiff := (Complex.nonneg_iff.mp (trace_mul_proj_nonneg (P := Q - P) hρ
    (by rw [Matrix.conjTranspose_sub, hQh, hPh])
    (by rw [sub_mul, mul_sub, mul_sub, hQ2, hQP, hPQ, hP2]; abel))).1
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm ρ P, ← trace_relTrace_eq]
    at hQPdiff
  have h1Qdiff := (Complex.nonneg_iff.mp (trace_mul_proj_nonneg (P := 1 - Q) hρ
    (by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh])
    (by rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hQ2]; abel))).1
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re] at h1Qdiff
  exact ⟨hre, by linarith, by linarith, him.symm⟩

/-- Theorem 33 (`thm_trel`, `qrf.tex:1185, 1196`): for every positive semidefinite operator $\rho$
not supported on $\mathcal{H}_{\mathrm{phys}}^{(N \otimes M)}$, the relational trace
$\mathrm{Trel}_{(M)}$ is strictly trace-decreasing. -/
theorem trace_relTrace_lt_trace_of_not_mem_prodPhys {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N M : ℕ} [NeZero N] [NeZero M] {ρ : SystemMat G (N + M)}
    (hρ : ρ.PosSemidef) (hnot : ρ ∉ prodPhysSubalgebra G N M) :
    (relTrace G N M ρ).trace.re < ρ.trace.re := by
  have hle := (trace_relTrace_le_trace G N M hρ).2.2.1
  refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
  let P : SystemMat G (N + M) := tensorMat (physProj G N) (physProj G M)
  let Q : SystemMat G (N + M) := 1 - P
  have hPh : Pᴴ = P := by
    simp only [P, tensorMat_conjTranspose, physProj_conjTranspose]
  have hP2 : P * P = P := by
    simp only [P, tensorMat_mul_tensorMat, physProj_mul_physProj]
  have hQh : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hQ2 : Q * Q = Q := by
    simp only [Q, mul_sub, sub_mul, one_mul, mul_one, hP2, sub_self, sub_zero]
  have hQρQ_psd : (Q * ρ * Q).PosSemidef := by
    simpa only [hQh] using hρ.conjTranspose_mul_mul_same Q
  have hQρQ_tr_re : RCLike.re (Q * ρ * Q).trace = 0 := by
    have htr_eq : (Q * ρ * Q).trace = ρ.trace - (relTrace G N M ρ).trace := by
      rw [Matrix.trace_mul_cycle, hQ2, trace_relTrace_eq]
      simp only [Q, sub_mul, one_mul, Matrix.trace_sub, P]
    rw [htr_eq]
    change (ρ.trace - (relTrace G N M ρ).trace).re = 0
    simp only [Complex.sub_re, heq, sub_self]
  have hQρQ_zero : Q * ρ * Q = 0 := hQρQ_psd.re_trace_eq_zero_iff.mp hQρQ_tr_re
  have hρQ : ρ * Q = 0 := by
    have hvec : ∀ v : (Fin (N + M) → G) → ℂ, (ρ * Q) *ᵥ v = 0 := by
      intro v
      rw [← Matrix.mulVec_mulVec]
      refine hρ.dotProduct_mulVec_zero_iff.mp ?_
      have h1 : star v ⬝ᵥ ((Q * ρ * Q) *ᵥ v) = 0 := by
        rw [hQρQ_zero, Matrix.zero_mulVec, dotProduct_zero]
      have h2 : star (Q *ᵥ v) ⬝ᵥ (ρ *ᵥ (Q *ᵥ v)) = star v ⬝ᵥ ((Q * ρ * Q) *ᵥ v) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQh,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      exact h2.trans h1
    ext i j
    have h := congrFun (hvec (Pi.single j 1)) i
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Pi.zero_apply, Matrix.zero_apply] using h
  have hQρ : Q * ρ = 0 := by
    have h := congrArg Matrix.conjTranspose hρQ
    simpa only [Matrix.conjTranspose_mul, hQh, hρ.isHermitian.eq, Matrix.conjTranspose_zero] using h
  have hPρ : P * ρ = ρ := by
    have h : (1 - P) * ρ = 0 := hQρ
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have hρP : ρ * P = ρ := by
    have h : ρ * (1 - P) = 0 := hρQ
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  rw [mem_prodPhysSubalgebra_iff]
  refine ⟨fun ψ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [prodPhysSubspace_def, ← hPρ, toEuclideanLin_mul_apply]
    exact LinearMap.mem_range_self _ _
  · have hPψ : Matrix.toEuclideanLin P ψ = 0 := by
      refine ext_inner_left ℂ fun φ ↦ ?_
      rw [inner_zero_right, ← hPh, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal _ _).mp hψ _ (LinearMap.mem_range_self _ _)
    rw [← hρP, toEuclideanLin_mul_apply, hPψ, map_zero]

/-- Theorem 33 (`thm_trel`, `qrf.tex:1185, 1196`): a positive semidefinite operator $\rho$ has
$\mathrm{tr}(\mathrm{Trel}_{(M)}(\rho)) = \mathrm{tr}(\rho)$ if and only if
$\rho \in \mathcal{A}_{\mathrm{phys}}^{(N \otimes M)}$. -/
theorem trace_relTrace_eq_trace_iff_mem_prodPhys {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N M : ℕ} [NeZero N] [NeZero M] {ρ : SystemMat G (N + M)}
    (hρ : ρ.PosSemidef) :
    (relTrace G N M ρ).trace = ρ.trace ↔ ρ ∈ prodPhysSubalgebra G N M := by
  refine ⟨fun heq ↦ ?_, trace_relTrace_eq_of_mem_prodPhys⟩
  by_contra hnot
  have hlt := trace_relTrace_lt_trace_of_not_mem_prodPhys hρ hnot
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- `relTrace` preserves observational equivalence (`thm_trel`, `qrf.tex:1186`). -/
theorem relTrace_eq_of_obsEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] {ρ σ : SystemMat G (N + M)} (hobs : ObsEquiv ρ σ) :
    relTrace G N M ρ = relTrace G N M σ := by
  rw [obsEquiv_iff_forall_invSubalgebra] at hobs
  refine eq_of_forall_hsInner_left fun A ↦ ?_
  rw [hsInner_def, hsInner_def, ← trace_mul_relTrace, ← trace_mul_relTrace]
  exact hobs _ (physSubalgebra_le_invSubalgebra (relEmbedFull_mem_physSubalgebra G N M Aᴴ))

/-- `relTrace` preserves symmetry equivalence. -/
theorem relTrace_eq_of_symEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] {ρ σ : SystemMat G (N + M)} (hsym : SymEquiv ρ σ) :
    relTrace G N M ρ = relTrace G N M σ := relTrace_eq_of_obsEquiv hsym.obsEquiv

/-- $\mathrm{Trel}_{(M)} \circ \hat\Pi_{\mathrm{phys}}^{(N+M)} = \mathrm{Trel}_{(M)}$
(`qrf.tex:1198`). -/
@[simp]
theorem relTrace_comp_physSuperop (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] :
    (relTrace G N M).comp (physSuperop G (N + M)) = relTrace G N M := by
  refine eq_relTrace_of_forall_trace_mul G N M _ fun A ρ ↦ ?_
  rw [LinearMap.comp_apply, ← trace_mul_relTrace, trace_relEmbedFull_mul_physSuperop]

/-- Decomposition $\mathrm{Trel}_{(M)} = \hat\Pi_{\mathrm{phys}}^{(N)} \circ \mathrm{Tr}_{(M)}
\circ \hat\Pi_{\mathrm{phys}}^{(N+M)}$ (`eqTrelVersusTr`, `qrf.tex:1202`). -/
theorem relTrace_eq_physSuperop_partialTraceLast_physSuperop (G : Type*) [CommGroup G]
    [Fintype G] [DecidableEq G] (N M : ℕ) [NeZero N] [NeZero M] :
    relTrace G N M =
      (physSuperop G N).comp ((partialTraceLast G N M).comp (physSuperop G (N + M))) := by
  symm; refine eq_relTrace_of_forall_trace_mul G N M _ fun A ρ ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [relEmbedFull_apply, ← physSuperop_tensorMat_one_of_mem (physSuperop_mem_physSubalgebra A),
    trace_physSuperop_mul, ← trace_partialTraceLast, partialTraceLast_tensorMat_one_mul,
    trace_physSuperop_mul]

/-- Counterexample showing non-relationality of standard $\mathrm{Tr}_{(M)}$ (`qrf.tex:1206`). -/
theorem uniformPhysState_partialTraceLast_not_mem_physSubalgebra (G : Type*) [CommGroup G]
    [Fintype G] [DecidableEq G] [Nontrivial G] (N M : ℕ) [NeZero N] [NeZero M] :
    let ρ : SystemMat G (N + M) :=
      ((Fintype.card G ^ (N + M - 1) : ℂ)⁻¹) • physProj G (N + M)
    ρ.IsDensityMatrix ∧ ρ ∈ physSubalgebra G (N + M) ∧
    (relTrace G N M ρ).trace = (Fintype.card G : ℂ)⁻¹ ∧
    partialTraceLast G N M ρ = ((Fintype.card G ^ N : ℂ)⁻¹) • 1 ∧
    partialTraceLast G N M ρ ∉ physSubalgebra G N := by
  intro ρ; have hN := NeZero.pos N; have hM := NeZero.pos M
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdens : ρ.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]; refine ⟨?_, by simp [ρ, trace_physProj]⟩
    have hPpsd : (physProj G (N + M)).PosSemidef := by
      nth_rw 1 [← physProj_mul_physProj G (N + M), ← physProj_conjTranspose G (N + M)]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact (show ((Fintype.card G ^ (N + M - 1) : ℝ)⁻¹ : ℝ) • physProj G (N + M) = ρ by
      ext i j; simp [ρ]) ▸ hPpsd.smul (by positivity)
  have htr : (relTrace G N M ρ).trace = (Fintype.card G : ℂ)⁻¹ := by
    rw [trace_relTrace_eq, mul_smul_comm,
      show tensorMat (physProj G N) (physProj G M) * physProj G (N + M) =
          tensorMat (physProj G N) (physProj G M) by
        rw [← physProj_tensor_one_mul_physProj, mul_assoc, physProj_mul_physProj],
      Matrix.trace_smul, trace_tensorMat, trace_physProj, trace_physProj, smul_eq_mul,
      show (Fintype.card G ^ (N - 1) : ℂ) * (Fintype.card G ^ (M - 1) : ℂ) =
          Fintype.card G ^ (N + M - 2) by
        norm_cast; rw [← pow_add, show N - 1 + (M - 1) = N + M - 2 by omega],
      show (Fintype.card G ^ (N + M - 1) : ℂ) = Fintype.card G * Fintype.card G ^ (N + M - 2) by
        norm_cast; rw [← pow_succ', show N + M - 2 + 1 = N + M - 1 by omega]]
    have hpow2 : (Fintype.card G ^ (N + M - 2) : ℂ) ≠ 0 := by
      norm_cast; exact pow_ne_zero _ Fintype.card_ne_zero
    field_simp
  have hpt : partialTraceLast G N M ρ = ((Fintype.card G ^ N : ℂ)⁻¹) • 1 := by
    have hptP : partialTraceLast G N M (physProj G (N + M)) =
        (Fintype.card G ^ (M - 1) : ℂ) • (1 : SystemMat G N) := by
      ext x y; rw [partialTraceLast_entry, ← physAvgGlobal_eq_physProj, physAvgGlobal_def]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum,
        globalTransMat_add, tensorMat_apply, Equiv.apply_symm_apply]
      have hterm (m : Fin M → G) : ∑ g : G,
          globalTransMat G N g x y * globalTransMat G M g m m = (1 : SystemMat G N) x y := by
        rw [Finset.sum_eq_single (1 : G)]
        · rw [globalTransMat_one, globalTransMat_one]; simp
        · intro g _ hg; rw [show globalTransMat G M g m m = 0 by
            rw [globalTransMat_entry, ite_eq_right_iff]; intro hc
            exact absurd (mul_right_cancel (by simpa using (congrFun hc 0).symm :
              g * m 0 = 1 * m 0)) hg, mul_zero]
        · simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Nat.cast_pow,
        show (Fintype.card G : ℂ) ^ M = Fintype.card G * Fintype.card G ^ (M - 1) by
          norm_cast; rw [← pow_succ', show M - 1 + 1 = M by omega]]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    rw [show ρ = ((Fintype.card G ^ (N + M - 1) : ℂ)⁻¹) • physProj G (N + M) from rfl,
      map_smul, hptP, smul_smul, show (Fintype.card G ^ (N + M - 1) : ℂ) =
        Fintype.card G ^ N * Fintype.card G ^ (M - 1) by
      norm_cast; rw [← pow_add, show N + (M - 1) = N + M - 1 by omega]]
    have hpowM1 : (Fintype.card G ^ (M - 1) : ℂ) ≠ 0 := by
      norm_cast; exact pow_ne_zero _ Fintype.card_ne_zero
    congr 1; field_simp
  refine ⟨hdens, SMulMemClass.smul_mem _ (physProj_mem_physSubalgebra G (N + M)), htr, hpt, ?_⟩
  intro hnot; rw [hpt] at hnot
  have h1mem : (1 : SystemMat G N) ∈ physSubalgebra G N :=
    (show (Fintype.card G ^ N : ℂ) • ((Fintype.card G ^ N : ℂ)⁻¹ • (1 : SystemMat G N)) = 1 by
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hcard), one_smul]) ▸
      SMulMemClass.smul_mem _ hnot
  have _ : Nontrivial (MulChar G ℂ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_mulChar_complex]; exact Fintype.one_lt_card)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : MulChar G ℂ)
  have hz := (mem_physSubalgebra_iff.mp h1mem).2 _
    (charState_mem_orthogonal_physSubspace (fun _ ↦ 1) hχ)
  rw [toEuclideanLin_one] at hz
  have hn := norm_charState (G := G) (N := N) (fun _ ↦ 1) χ
  rw [hz, norm_zero] at hn; exact zero_ne_one hn

/-- Conditional $N$-particle relational state (`TheConditionalState`, `qrf.tex:1215`). -/
noncomputable def condRelState (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (ρ : SystemMat G (N + M)) : SystemMat G N :=
  ((ρ * physProj G (N + M)).trace)⁻¹ • relTrace G N M ρ

/-- Defining equality of `condRelState`. -/
theorem condRelState_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (ρ : SystemMat G (N + M)) :
    condRelState G N M ρ = ((ρ * physProj G (N + M)).trace)⁻¹ • relTrace G N M ρ := by rfl

/-- `condRelState` is positive semidefinite whenever $\rho$ is positive semidefinite. -/
theorem condRelState_posSemidef (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] {ρ : SystemMat G (N + M)} (hρ : ρ.PosSemidef) :
    (condRelState G N M ρ).PosSemidef := by
  rcases Complex.nonneg_iff.mp (trace_mul_proj_nonneg hρ (physProj_conjTranspose G (N + M))
    (physProj_mul_physProj G (N + M))) with ⟨hre, him⟩
  rw [show condRelState G N M ρ = (((ρ * physProj G (N + M)).trace.re)⁻¹ : ℝ) • relTrace G N M ρ
      by ext i j; simp [condRelState_def, Complex.ofReal_inv,
        show (((ρ * physProj G (N + M)).trace.re : ℝ) : ℂ) =
          (ρ * physProj G (N + M)).trace from Complex.ext rfl him]]
  exact (posSemidef_relTrace hρ).smul (inv_nonneg.mpr hre)

/-- Subnormalization of the conditional relational state (`TheConditionalState`, `qrf.tex:1213`). -/
theorem trace_condRelState_nonneg_and_le_one (G : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] (N M : ℕ) [NeZero N] [NeZero M] {ρ : SystemMat G (N + M)}
    (hρ : ρ.IsDensityMatrix) (hpos : 0 < (ρ * physProj G (N + M)).trace.re) :
    0 ≤ (condRelState G N M ρ).trace.re ∧ (condRelState G N M ρ).trace.re ≤ 1 ∧
    (condRelState G N M ρ).trace.im = 0 := by
  have himQ := (Complex.nonneg_iff.mp (trace_mul_proj_nonneg hρ.posSemidef
    (physProj_conjTranspose G (N + M)) (physProj_mul_physProj G (N + M)))).2
  obtain ⟨h0, hle, _, him⟩ := trace_relTrace_le_trace G N M hρ.posSemidef
  have htr : (condRelState G N M ρ).trace =
      ((((ρ * physProj G (N + M)).trace.re)⁻¹ * (relTrace G N M ρ).trace.re : ℝ) : ℂ) := by
    rw [condRelState_def, Matrix.trace_smul, smul_eq_mul,
      show (ρ * physProj G (N + M)).trace = ((ρ * physProj G (N + M)).trace.re : ℂ) from
        Complex.ext rfl himQ.symm,
      show (relTrace G N M ρ).trace = ((relTrace G N M ρ).trace.re : ℂ) from
        Complex.ext rfl him]; push_cast; rfl
  rw [htr]
  exact ⟨mul_nonneg (inv_nonneg.mpr hpos.le) h0,
    by rw [← div_eq_inv_mul]; exact (div_le_one hpos).mpr hle, rfl⟩

/-- Conditional expectation value formula for `condRelState` (`TheConditionalState`). -/
theorem trace_mul_condRelState (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] (E : SystemMat G N) (ρ : SystemMat G (N + M)) :
    (E * condRelState G N M ρ).trace =
      (relEmbedFull G N M E * physSuperop G (N + M) ρ).trace /
        (ρ * physProj G (N + M)).trace := by
  rw [condRelState_def, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ← trace_mul_relTrace, trace_relEmbedFull_mul_physSuperop]

/-- Theorem 34 (`TheConditionalState`, `qrf.tex:1211-1220`). -/
theorem theConditionalState (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N M : ℕ) [NeZero N] [NeZero M] {E : SystemMat G N} (hE : E ∈ physSubalgebra G N)
    (hEh : Eᴴ = E) (hE2 : E * E = E) {ρ : SystemMat G (N + M)} (hρ : ρ.IsDensityMatrix)
    (hpos : 0 < (ρ * physProj G (N + M)).trace.re) :
    (condRelState G N M ρ).PosSemidef ∧ 0 ≤ (condRelState G N M ρ).trace.re ∧
    (condRelState G N M ρ).trace.re ≤ 1 ∧ (ρ * physProj G (N + M)).trace.re ≤ 1 ∧
    0 ≤ (E * condRelState G N M ρ).trace.re ∧
    (E * condRelState G N M ρ).trace.re ≤ (condRelState G N M ρ).trace.re ∧
    (E * condRelState G N M ρ).trace.im = 0 ∧
    (E * condRelState G N M ρ).trace =
      ((relAlgEmbed G N M ⟨E, hE⟩).1 * physSuperop G (N + M) ρ).trace /
        (ρ * physProj G (N + M)).trace := by
  have hcond_psd := condRelState_posSemidef G N M hρ.posSemidef
  obtain ⟨h0, h1, _⟩ := trace_condRelState_nonneg_and_le_one G N M hρ hpos
  have h1Q := (Complex.nonneg_iff.mp (trace_mul_proj_nonneg (P := 1 - physProj G (N + M))
    hρ.posSemidef (by simp)
    (by simp only [sub_mul, mul_sub, one_mul, mul_one, physProj_mul_physProj]; abel))).1
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, hρ.trace, Complex.one_re] at h1Q
  rcases Complex.nonneg_iff.mp (trace_mul_proj_nonneg hcond_psd hEh hE2) with ⟨hE0, hEim⟩
  rw [Matrix.trace_mul_comm] at hE0 hEim
  have hPEpsd := (Complex.nonneg_iff.mp (trace_mul_proj_nonneg (P := physProj G N - E)
    hcond_psd (by simp [hEh]) (by simp only [sub_mul, mul_sub, physProj_mul_physProj,
      physProj_mul_eq_self_of_mem hE, mul_physProj_eq_self_of_mem hE, hE2]; abel))).1
  have hcond_mem : condRelState G N M ρ ∈ physSubalgebra G N := by
    rw [condRelState_def]; exact SMulMemClass.smul_mem _ (relTrace_mem_physSubalgebra G N M ρ)
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm _ (physProj G N),
    physProj_mul_eq_self_of_mem hcond_mem, Matrix.trace_mul_comm _ E] at hPEpsd
  exact ⟨hcond_psd, h0, h1, by linarith, hE0, by linarith, hEim.symm, by
    rw [trace_mul_condRelState, relEmbedFull_apply, physSuperop_eq_self_iff.mpr hE,
      relAlgEmbed_eq_tensorMat]⟩

/-- Action of $\mathrm{Trel}_{(M)}$ on invariant basis operators (`qrf.tex:1244`). -/
theorem relTrace_ketBra_charState_basis {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N M : ℕ} [NeZero N] [NeZero M] (hN jN : Fin (N - 1) → G) (hM jM : Fin M → G) :
    relTrace G N M (ketBra (charState (appendRel hN hM) 1) (charState (appendRel jN jM) 1)) =
      if ∃ g : G, hM = (fun m ↦ g * jM m) then
        ((Fintype.card G : ℂ)⁻¹) • ketBra (charState hN 1) (charState jN 1)
      else 0 := by
  classical
  let L := relTrace G N M
    (ketBra (charState (appendRel hN hM) 1) (charState (appendRel jN jM) 1))
  let R : SystemMat G N := if ∃ g : G, hM = (fun m ↦ g * jM m) then
    ((Fintype.card G : ℂ)⁻¹) • ketBra (charState hN 1) (charState jN 1) else 0
  have hRmem : R ∈ physSubalgebra G N := by
    dsimp only [R]; split_ifs
    · exact SMulMemClass.smul_mem _ (ketBra_charState_mem_physSubalgebra hN jN)
    · exact zero_mem _
  have hLmem : L ∈ physSubalgebra G N := relTrace_mem_physSubalgebra G N M _
  change L = R; rw [physSubalgebra_eq_sum_ketBra hLmem, physSubalgebra_eq_sum_ketBra hRmem]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (· • ketBra (charState h 1) (charState j 1)) ?_
  have hLval : ⟪charState h 1, Matrix.toEuclideanLin L (charState j 1)⟫_ℂ =
      ((Fintype.card G : ℂ)⁻¹) * ∑ a : G, ∑ g : Fin M → G,
        ⟪charState (appendRel h (fun m ↦ a * g m)) 1, charState (appendRel hN hM) 1⟫_ℂ *
        ⟪charState (appendRel jN jM) 1, charState (appendRel j g) 1⟫_ℂ := by
    rw [← hsInner_ketBra_left, hsInner_def, ketBra_conjTranspose, ← trace_mul_relTrace,
      relEmbedFull_eq_relAlgEmbed,
      show (⟨physSuperop G N (ketBra (charState j 1) (charState h 1)),
          physSuperop_mem_physSubalgebra _⟩ : physSubalgebra G N) =
          ⟨ketBra (charState j 1) (charState h 1), ketBra_charState_mem_physSubalgebra j h⟩ from
        Subtype.ext (physSuperop_eq_self_iff.mpr (ketBra_charState_mem_physSubalgebra j h)),
      relAlgEmbed_ketBra_charState, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    congr 1; simp_rw [Finset.sum_mul, Matrix.trace_sum, ketBra_mul_ketBra, Matrix.trace_smul,
      trace_ketBra, smul_eq_mul]
  rw [hLval]
  by_cases hj : j = jN
  · subst j
    have hgsum (a : G) : ∑ g : Fin M → G,
        ⟪charState (appendRel h (fun m ↦ a * g m)) 1, charState (appendRel hN hM) 1⟫_ℂ *
        ⟪charState (appendRel jN jM) 1, charState (appendRel jN g) 1⟫_ℂ =
        ⟪charState (appendRel h (fun m ↦ a * jM m)) 1, charState (appendRel hN hM) 1⟫_ℂ := by
      rw [Finset.sum_eq_single jM]
      · simp
      · intro g _ hg
        simp [inner_charState_of_ne (Or.inl fun hc ↦ hg (appendRel_eq_iff.mp hc).2.symm)]
      · simp
    simp_rw [hgsum]; by_cases hh : h = hN
    · subst h; dsimp only [R]; split_ifs with hex
      · rcases hex with ⟨g₀, rfl⟩
        rw [Finset.sum_eq_single g₀]
        · simp [toEuclideanLin_ketBra]
        · intro a _ ha
          have hne : appendRel (N := N) (M := M) hN (fun m ↦ a * jM m) ≠
              appendRel (N := N) (M := M) hN (fun m ↦ g₀ * jM m) := by
            intro hc
            have h0 : a * jM 0 = g₀ * jM 0 :=
              congrFun ((appendRel_eq_iff (N := N) (M := M)).mp hc).2 0
            exact ha (mul_right_cancel h0)
          simp [inner_charState_of_ne (Or.inl hne)]
        · simp
      · simp [Finset.sum_eq_zero fun a _ ↦ inner_charState_of_ne (Or.inl fun hc ↦
          hex ⟨a, (appendRel_eq_iff.mp hc).2.symm⟩)]
    · have h0 : ∑ a : G, ⟪charState (appendRel h (fun m ↦ a * jM m)) 1,
          charState (appendRel hN hM) 1⟫_ℂ = 0 := Finset.sum_eq_zero fun a _ ↦
        inner_charState_of_ne (Or.inl fun hc ↦ hh (appendRel_eq_iff.mp hc).1)
      dsimp only [R]; split_ifs
      · simp [h0, toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hh)]
      · simp [h0]
  · have h0 : ∀ a : G, ∑ g : Fin M → G,
        ⟪charState (appendRel h (fun m ↦ a * g m)) 1, charState (appendRel hN hM) 1⟫_ℂ *
        ⟪charState (appendRel jN jM) 1, charState (appendRel j g) 1⟫_ℂ = 0 := fun a ↦
      Finset.sum_eq_zero fun g _ ↦ by
        simp [inner_charState_of_ne (Or.inl fun hc ↦ hj (appendRel_eq_iff.mp hc).1.symm)]
    dsimp only [R]; split_ifs
    · simp [h0, toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl (Ne.symm hj))]
    · simp [h0]

end Papers.arxiv_2011_01951
