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

public import Papers.arxiv_2011_01951.Subalgebras
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Particle-$i$ Alignment and Bipartite $(N+M)$-Particle Partial Traces

This module defines particle-$i$ configuration insertion/removal, aligned kets
$|e\rangle_i \otimes |\varphi\rangle_{\bar i}$ and operators
$|e\rangle\langle e|_i \otimes A_{\bar i}$, alignable state and observable predicates, and the
$(N+M)$-particle bipartite tensor-product and partial-trace infrastructure.

## Main declarations

* `Papers.arxiv_2011_01951.insertConfig`, `Papers.arxiv_2011_01951.removeConfig`,
  `Papers.arxiv_2011_01951.alignKet`, `Papers.arxiv_2011_01951.alignOp`,
  `Papers.arxiv_2011_01951.IsParticleAlignable`, `Papers.arxiv_2011_01951.IsAlignable`,
  `Papers.arxiv_2011_01951.IsParticleAlignableOp`, `Papers.arxiv_2011_01951.IsAlignableOp`:
  particle-$i$ alignment maps and alignable state/observable predicates.
* `Papers.arxiv_2011_01951.splitConfigEquiv`, `Papers.arxiv_2011_01951.appendRel`,
  `Papers.arxiv_2011_01951.tensorMat`, `Papers.arxiv_2011_01951.tensorRightOne`,
  `Papers.arxiv_2011_01951.partialTraceLast`,
  `Papers.arxiv_2011_01951.hsAdjoint_tensorRightOne`: $(N+M)$-particle tensor embeddings and
  partial trace $\mathrm{Tr}_{(M)}$ with Hilbert-Schmidt duality.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex`): `DefAlignable`, alignable-observable
  definition
  (`qrf.tex:775`), bipartite embedding and partial trace (`em1`, `qrf.tex:901-914`).
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder Kronecker

/-! ### Particle-$i$ configuration insertion, removal, and alignable states/observables -/

/-- Insert configuration `a : G` at particle slot `i : Fin N` into `y : Fin (N - 1) → G`. -/
def insertConfig {N : ℕ} {G : Type*} (i : Fin N) (a : G)
    (y : Fin (N - 1) → G) : Fin N → G :=
  fun k ↦
    if hk : k.val < i.val then y ⟨k.val, by omega⟩
    else if hki : k.val = i.val then a
    else y ⟨k.val - 1, by omega⟩

theorem insertConfig_apply {N : ℕ} {G : Type*} (i : Fin N) (a : G)
    (y : Fin (N - 1) → G) (k : Fin N) :
    insertConfig i a y k =
      if hk : k.val < i.val then y ⟨k.val, by omega⟩
      else if hki : k.val = i.val then a
      else y ⟨k.val - 1, by omega⟩ := by
  rfl

/-- Remove particle slot `i : Fin N` from an $N$-particle configuration `x : Fin N → G`. -/
def removeConfig {N : ℕ} {G : Type*} (i : Fin N)
    (x : Fin N → G) : Fin (N - 1) → G :=
  fun j ↦
    if j.val < i.val then x ⟨j.val, by omega⟩
    else x ⟨j.val + 1, by omega⟩

theorem removeConfig_apply {N : ℕ} {G : Type*} (i : Fin N)
    (x : Fin N → G) (j : Fin (N - 1)) :
    removeConfig i x j =
      if j.val < i.val then x ⟨j.val, by omega⟩
      else x ⟨j.val + 1, by omega⟩ := by
  rfl

@[simp]
theorem insertConfig_self {N : ℕ} {G : Type*} (i : Fin N) (a : G)
    (y : Fin (N - 1) → G) :
    insertConfig i a y i = a := by
  simp [insertConfig]

@[simp]
theorem removeConfig_insertConfig {N : ℕ} {G : Type*} (i : Fin N) (a : G)
    (y : Fin (N - 1) → G) :
    removeConfig i (insertConfig i a y) = y := by
  ext j
  by_cases hj : j.val < i.val
  · simp [removeConfig, insertConfig, hj]
  · have hgt : ¬ j.val + 1 < i.val := by omega
    have hne : j.val + 1 ≠ i.val := by omega
    simp [removeConfig, insertConfig, hj, hgt, hne]

@[simp]
theorem insertConfig_removeConfig {N : ℕ} {G : Type*} (i : Fin N)
    (x : Fin N → G) :
    insertConfig i (x i) (removeConfig i x) = x := by
  ext k
  by_cases hlt : k.val < i.val
  · simp [insertConfig, removeConfig, hlt]
  · by_cases heq : k.val = i.val
    · have hk : k = i := Fin.ext heq
      subst hk; simp
    · have hge : ¬ k.val - 1 < i.val := by omega
      have hk1 : (⟨k.val - 1 + 1, by omega⟩ : Fin N) = k := Fin.ext (by dsimp only; omega)
      simp [insertConfig, removeConfig, hlt, heq, hge, hk1]

@[simp]
theorem insertConfig_zero_one {N : ℕ} [NeZero N] {G : Type*} [MulOneClass G]
    (h : Fin (N - 1) → G) :
    insertConfig (0 : Fin N) 1 h = configOfRel 1 h := by
  ext k
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0; simp
  · simp [insertConfig, configOfRel_apply, relCoord_def, hk]

/-- Bijection splitting `Fin N → G` into particle `i`'s configuration and the remaining
`Fin (N - 1) → G` tuple. -/
def insertRemoveEquiv (G : Type*) {N : ℕ} (i : Fin N) :
    G × (Fin (N - 1) → G) ≃ (Fin N → G) where
  toFun p := insertConfig i p.1 p.2
  invFun x := (x i, removeConfig i x)
  left_inv p := by ext <;> simp
  right_inv x := insertConfig_removeConfig i x

@[simp]
theorem insertRemoveEquiv_apply (G : Type*) {N : ℕ} (i : Fin N) (p : G × (Fin (N - 1) → G)) :
    insertRemoveEquiv G i p = insertConfig i p.1 p.2 := by
  rfl

@[simp]
theorem insertRemoveEquiv_symm_apply (G : Type*) {N : ℕ} (i : Fin N) (x : Fin N → G) :
    (insertRemoveEquiv G i).symm x = (x i, removeConfig i x) := by
  rfl

/-- Particle-$i$ aligned ket $|e\rangle_i \otimes |\varphi\rangle_{\bar i} \in
\mathcal{H}^{\otimes N}$. -/
noncomputable def alignKet {G : Type*} [One G] [Fintype G] {N : ℕ}
    (i : Fin N) (φ : SystemSpace G (N - 1)) : SystemSpace G N :=
  ∑ y : Fin (N - 1) → G, φ y • configKet (insertConfig i 1 y)

theorem alignKet_def {G : Type*} [One G] [Fintype G] {N : ℕ}
    (i : Fin N) (φ : SystemSpace G (N - 1)) :
    alignKet i φ = ∑ y : Fin (N - 1) → G, φ y • configKet (insertConfig i 1 y) := by
  rfl

theorem alignKet_apply {G : Type*} [One G] [Fintype G] [DecidableEq G] {N : ℕ}
    (i : Fin N) (φ : SystemSpace G (N - 1)) (x : Fin N → G) :
    alignKet i φ x = if x i = 1 then φ (removeConfig i x) else 0 := by
  rw [← inner_configKet_left, alignKet_def, inner_sum]
  by_cases hx : x i = 1
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_eq_single (removeConfig i x)]
    · have hins : insertConfig i 1 (removeConfig i x) = x := by
        rw [← hx]; exact insertConfig_removeConfig i x
      rw [hins, inner_smul_right, inner_configKet_self, mul_one]
    · intro y _ hy
      have hne : x ≠ insertConfig i 1 y := fun hc ↦
        hy (by simpa using (congrArg (removeConfig i) hc).symm)
      rw [inner_smul_right, inner_configKet_of_ne hne, mul_zero]
    · simp
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : x ≠ insertConfig i 1 y := fun hc ↦ hx (by simpa using congrFun hc i)
    rw [inner_smul_right, inner_configKet_of_ne hne, mul_zero]

@[simp]
theorem alignKet_configKet {G : Type*} [One G] [Fintype G] {N : ℕ}
    (i : Fin N) (y : Fin (N - 1) → G) :
    alignKet i (configKet y) = configKet (insertConfig i 1 y) := by
  rw [alignKet_def, Finset.sum_eq_single y]
  · simp
  · intro z _ hzy; rw [configKet_apply_of_ne hzy, zero_smul]
  · simp

@[simp]
theorem inner_alignKet {G : Type*} [One G] [Fintype G] {N : ℕ}
    (i : Fin N) (φ₁ φ₂ : SystemSpace G (N - 1)) :
    ⟪alignKet i φ₁, alignKet i φ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ := by
  rw [alignKet_def, alignKet_def, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single y]
  · simp [inner_smul_left, inner_smul_right, mul_comm]
  · intro z _ hzy
    have hne : insertConfig i (1 : G) y ≠ insertConfig i 1 z := fun hc ↦
      hzy (by simpa using (congrArg (removeConfig i) hc).symm)
    rw [inner_smul_left, inner_smul_right, inner_configKet_of_ne hne, mul_zero, mul_zero]
  · simp

@[simp]
theorem norm_alignKet {G : Type*} [One G] [Fintype G] {N : ℕ}
    (i : Fin N) (φ : SystemSpace G (N - 1)) :
    ‖alignKet i φ‖ = ‖φ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_alignKet]

/-- Particle-$i$ aligned operator $|e\rangle\langle e|_i \otimes A_{\bar i} \in
\mathcal{L}(\mathcal{H}^{\otimes N})$. -/
noncomputable def alignOp {G : Type*} [One G] {N : ℕ}
    (i : Fin N) (A : SystemMat G (N - 1)) : SystemMat G N :=
  let _ := Classical.decEq G
  Matrix.of fun x y ↦ if x i = 1 ∧ y i = 1 then A (removeConfig i x) (removeConfig i y) else 0

theorem alignOp_apply {G : Type*} [One G] [DecidableEq G] {N : ℕ}
    (i : Fin N) (A : SystemMat G (N - 1)) (x y : Fin N → G) :
    alignOp i A x y =
      if x i = 1 ∧ y i = 1 then A (removeConfig i x) (removeConfig i y) else 0 := by
  simp only [alignOp, Matrix.of_apply]
  congr

@[simp]
theorem alignOp_conjTranspose {G : Type*} [One G] {N : ℕ}
    (i : Fin N) (A : SystemMat G (N - 1)) :
    (alignOp i A)ᴴ = alignOp i Aᴴ := by
  classical
  ext x y
  by_cases hx : x i = 1 <;> by_cases hy : y i = 1 <;> simp [alignOp_apply, hx, hy]

theorem alignOp_add {G : Type*} [One G] {N : ℕ}
    (i : Fin N) (A B : SystemMat G (N - 1)) :
    alignOp i (A + B) = alignOp i A + alignOp i B := by
  classical
  ext x y; by_cases h : x i = 1 ∧ y i = 1 <;> simp [alignOp_apply, h]

theorem alignOp_smul {G : Type*} [One G] {N : ℕ}
    (i : Fin N) (c : ℂ) (A : SystemMat G (N - 1)) :
    alignOp i (c • A) = c • alignOp i A := by
  classical
  ext x y; by_cases h : x i = 1 ∧ y i = 1 <;> simp [alignOp_apply, h]

theorem alignOp_mul {G : Type*} [One G] [Fintype G] {N : ℕ}
    (i : Fin N) (A B : SystemMat G (N - 1)) :
    alignOp i (A * B) = alignOp i A * alignOp i B := by
  classical
  ext x z
  rw [Matrix.mul_apply, ← (insertRemoveEquiv G i).sum_comp]
  by_cases hxz : x i = 1 ∧ z i = 1
  · simp only [alignOp_apply, hxz, and_self, ↓reduceIte, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single 1]
    · simp [insertRemoveEquiv, Matrix.mul_apply]
    · intro a _ ha; simp [insertRemoveEquiv, ha]
    · simp
  · simp only [alignOp_apply, hxz, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hx1 : x i = 1
    · have hz1 : z i ≠ 1 := fun hz ↦ hxz ⟨hx1, hz⟩
      simp [hz1]
    · simp [hx1]

theorem alignOp_ketBra {G : Type*} [One G] [Fintype G] {N : ℕ}
    (i : Fin N) (φ₁ φ₂ : SystemSpace G (N - 1)) :
    alignOp i (ketBra φ₁ φ₂) = ketBra (alignKet i φ₁) (alignKet i φ₂) := by
  classical
  ext x y
  simp only [alignOp_apply, ketBra_apply, alignKet_apply]
  by_cases hx : x i = 1 <;> by_cases hy : y i = 1 <;> simp [hx, hy]

/-- Definition of an $i$-alignable state (`DefAlignable`, `qrf.tex:638`):
$|\psi\rangle \simeq |e\rangle_i \otimes |\varphi\rangle_{\bar i}$ for some
$|\varphi\rangle_{\bar i} \in \mathcal{H}^{\otimes (N-1)}$. -/
def IsParticleAlignable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (i : Fin N) (ψ : SystemSpace G N) : Prop :=
  ∃ φ : SystemSpace G (N - 1), PureSymEquiv ψ (alignKet i φ)

theorem isParticleAlignable_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (i : Fin N) (ψ : SystemSpace G N) :
    IsParticleAlignable i ψ ↔ ∃ φ : SystemSpace G (N - 1), PureSymEquiv ψ (alignKet i φ) := by
  rfl

/-- A state $|\psi\rangle$ is alignable if it is $i$-alignable for some particle $i$. -/
def IsAlignable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (ψ : SystemSpace G N) : Prop :=
  ∃ i : Fin N, IsParticleAlignable i ψ

theorem isAlignable_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (ψ : SystemSpace G N) :
    IsAlignable ψ ↔ ∃ i : Fin N, IsParticleAlignable i ψ := by
  rfl

/-- Definition of an $i$-alignable operator (`qrf.tex:775`):
$U A U^\dagger = |e\rangle\langle e|_i \otimes A_{\bar i}$ for some
$U \in \mathcal{U}_{\mathrm{sym}}$ and $A_{\bar i} \in \mathcal{L}(\mathcal{H}^{\otimes (N-1)})$. -/
def IsParticleAlignableOp {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (i : Fin N) (A : SystemMat G N) : Prop :=
  ∃ (U : SystemMat G N) (A_sub : SystemMat G (N - 1)),
    IsGSystemSymmetry U ∧ conjAction U A = alignOp i A_sub

theorem isParticleAlignableOp_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (i : Fin N) (A : SystemMat G N) :
    IsParticleAlignableOp i A ↔
      ∃ (U : SystemMat G N) (A_sub : SystemMat G (N - 1)),
        IsGSystemSymmetry U ∧ conjAction U A = alignOp i A_sub := by
  rfl

/-- An operator $A$ is alignable if it is $i$-alignable for some particle $i$. -/
def IsAlignableOp {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (A : SystemMat G N) : Prop :=
  ∃ i : Fin N, IsParticleAlignableOp i A

theorem isAlignableOp_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (A : SystemMat G N) :
    IsAlignableOp A ↔ ∃ i : Fin N, IsParticleAlignableOp i A := by
  rfl

/-! ### $(N+M)$-particle bipartite splitting, tensor embeddings, and partial trace -/

/-- Canonical splitting of $(N+M)$-particle configurations into the first $N$ and last $M$
particles. -/
def splitConfigEquiv (G : Type*) (N M : ℕ) :
    (Fin (N + M) → G) ≃ (Fin N → G) × (Fin M → G) where
  toFun x := (fun i ↦ x ⟨i.val, by omega⟩, fun j ↦ x ⟨N + j.val, by omega⟩)
  invFun p k := if hk : k.val < N then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - N, by omega⟩
  left_inv x := by
    ext k
    by_cases hk : k.val < N
    · simp [hk]
    · have hk' : (⟨N + (k.val - N), by omega⟩ : Fin (N + M)) = k :=
        Fin.ext (by dsimp only; omega)
      simp [hk, hk']
  right_inv p := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ N + i.val < N := by omega
      simp [hnot]

theorem splitConfigEquiv_apply {G : Type*} {N M : ℕ} (x : Fin (N + M) → G) :
    splitConfigEquiv G N M x =
      (fun i ↦ x ⟨i.val, by omega⟩, fun j ↦ x ⟨N + j.val, by omega⟩) := by
  rfl

theorem splitConfigEquiv_symm_apply {G : Type*} {N M : ℕ}
    (p : (Fin N → G) × (Fin M → G)) (k : Fin (N + M)) :
    (splitConfigEquiv G N M).symm p k =
      if hk : k.val < N then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - N, by omega⟩ := by
  rfl

/-- Concatenation $(\mathbf{h}, \mathbf{g}) \in \mathcal{G}^{N+M-1}$ of an $(N-1)$-relation tuple
$\mathbf{h} \in \mathcal{G}^{N-1}$ and an $M$-tuple $\mathbf{g} \in \mathcal{G}^M$. -/
def appendRel {N M : ℕ} {G : Type*}
    (h : Fin (N - 1) → G) (g : Fin M → G) : Fin (N + M - 1) → G :=
  fun k ↦
    if hk : k.val < N - 1 then h ⟨k.val, hk⟩
    else g ⟨k.val - (N - 1), by omega⟩

theorem appendRel_apply {N M : ℕ} {G : Type*}
    (h : Fin (N - 1) → G) (g : Fin M → G) (k : Fin (N + M - 1)) :
    appendRel h g k =
      if hk : k.val < N - 1 then h ⟨k.val, hk⟩
      else g ⟨k.val - (N - 1), by omega⟩ := by
  rfl

/-- Bijection between `(Fin (N - 1) → G) × (Fin M → G)` and `Fin (N + M - 1) → G`. -/
def appendRelEquiv (G : Type*) (N M : ℕ) [NeZero N] :
    (Fin (N - 1) → G) × (Fin M → G) ≃ (Fin (N + M - 1) → G) where
  toFun p := appendRel p.1 p.2
  invFun l :=
    have := NeZero.ne N
    (fun i ↦ l ⟨i.val, by omega⟩, fun j ↦ l ⟨N - 1 + j.val, by omega⟩)
  left_inv p := by
    ext i
    · simp [appendRel, i.isLt]
    · have hnot : ¬ N - 1 + i.val < N - 1 := by omega
      simp [appendRel, hnot]
  right_inv l := by
    ext k
    by_cases hk : k.val < N - 1
    · simp [appendRel, hk]
    · have hk' : (⟨N - 1 + (k.val - (N - 1)), by omega⟩ : Fin (N + M - 1)) = k :=
        Fin.ext (by dsimp only; omega)
      simp [appendRel, hk, hk']

@[simp]
theorem appendRelEquiv_apply (G : Type*) (N M : ℕ) [NeZero N]
    (p : (Fin (N - 1) → G) × (Fin M → G)) :
    appendRelEquiv G N M p = appendRel p.1 p.2 := by
  rfl

@[simp]
theorem appendRelEquiv_symm_apply_fst (G : Type*) (N M : ℕ) [NeZero N]
    (l : Fin (N + M - 1) → G) (i : Fin (N - 1)) :
    ((appendRelEquiv G N M).symm l).1 i =
      l ⟨i.val, by have := NeZero.ne N; omega⟩ := by
  rfl

@[simp]
theorem appendRelEquiv_symm_apply_snd (G : Type*) (N M : ℕ) [NeZero N]
    (l : Fin (N + M - 1) → G) (j : Fin M) :
    ((appendRelEquiv G N M).symm l).2 j =
      l ⟨N - 1 + j.val, by have := NeZero.ne N; omega⟩ := by
  rfl

@[simp]
theorem appendRel_eq_iff {G : Type*} {N M : ℕ} [NeZero N]
    {h₁ h₂ : Fin (N - 1) → G} {g₁ g₂ : Fin M → G} :
    appendRel h₁ g₁ = appendRel h₂ g₂ ↔ h₁ = h₂ ∧ g₁ = g₂ :=
  ⟨fun heq ↦ Prod.ext_iff.mp ((appendRelEquiv G N M).injective (a₁ := (h₁, g₁)) (a₂ := (h₂, g₂))
    (by simpa [appendRelEquiv_apply] using heq)), fun ⟨rfl, rfl⟩ ↦ rfl⟩

/-- Tensor product $A \otimes B \in \mathcal{L}(\mathcal{H}^{\otimes (N+M)})$ of an $N$-particle
operator `A` and an $M$-particle operator `B`. -/
def tensorMat {G : Type*} {N M : ℕ} (A : SystemMat G N) (B : SystemMat G M) :
    SystemMat G (N + M) :=
  Matrix.reindex (splitConfigEquiv G N M).symm (splitConfigEquiv G N M).symm (A ⊗ₖ B)

theorem tensorMat_def {G : Type*} {N M : ℕ} (A : SystemMat G N) (B : SystemMat G M) :
    tensorMat A B =
      Matrix.reindex (splitConfigEquiv G N M).symm (splitConfigEquiv G N M).symm (A ⊗ₖ B) := by
  rfl

@[simp]
theorem tensorMat_apply {G : Type*} {N M : ℕ} (A : SystemMat G N) (B : SystemMat G M)
    (x y : Fin (N + M) → G) :
    tensorMat A B x y =
      A (splitConfigEquiv G N M x).1 (splitConfigEquiv G N M y).1 *
        B (splitConfigEquiv G N M x).2 (splitConfigEquiv G N M y).2 := by
  rfl

@[simp]
theorem tensorMat_conjTranspose {G : Type*} {N M : ℕ}
    (A : SystemMat G N) (B : SystemMat G M) :
    (tensorMat A B)ᴴ = tensorMat Aᴴ Bᴴ := by
  ext x y; simp

@[simp]
theorem tensorMat_one (G : Type*) [DecidableEq G] (N M : ℕ) :
    tensorMat (1 : SystemMat G N) (1 : SystemMat G M) = (1 : SystemMat G (N + M)) := by
  rw [tensorMat_def, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem tensorMat_mul_tensorMat {G : Type*} [Fintype G] {N M : ℕ}
    (A₁ A₂ : SystemMat G N) (B₁ B₂ : SystemMat G M) :
    tensorMat A₁ B₁ * tensorMat A₂ B₂ = tensorMat (A₁ * A₂) (B₁ * B₂) := by
  ext x z
  simp only [Matrix.mul_apply, tensorMat_apply, ← (splitConfigEquiv G N M).symm.sum_comp,
    Fintype.sum_prod_type, Equiv.apply_symm_apply, Finset.sum_mul_sum, mul_mul_mul_comm]

@[simp]
theorem trace_tensorMat {G : Type*} [Fintype G] {N M : ℕ}
    (A : SystemMat G N) (B : SystemMat G M) :
    (tensorMat A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorMat_apply,
    ← (splitConfigEquiv G N M).symm.sum_comp, Fintype.sum_prod_type, Equiv.apply_symm_apply,
    Finset.sum_mul_sum]

/-- Standard local observable embedding $A \mapsto A \otimes \mathbf{1}^{(M)}$ (`em1`,
`qrf.tex:902`). -/
def tensorRightOne (G : Type*) [DecidableEq G] (N M : ℕ) :
    SystemMat G N →ₗ[ℂ] SystemMat G (N + M) where
  toFun A := tensorMat A 1
  map_add' A₁ A₂ := by ext x y; simp [add_mul]
  map_smul' c A := by ext x y; simp [mul_assoc]

@[simp]
theorem tensorRightOne_apply {G : Type*} [DecidableEq G] {N M : ℕ} (A : SystemMat G N) :
    tensorRightOne G N M A = tensorMat A 1 := by
  rfl

/-- Standard partial trace $\mathrm{Tr}_{(M)} : \mathcal{L}(\mathcal{H}^{\otimes (N+M)}) \to
\mathcal{L}(\mathcal{H}^{\otimes N})$ over the last $M$ particles (`qrf.tex:914, 1184`). -/
def partialTraceLast (G : Type*) [Fintype G] (N M : ℕ) :
    SystemMat G (N + M) →ₗ[ℂ] SystemMat G N where
  toFun ρ := (Matrix.reindex (splitConfigEquiv G N M) (splitConfigEquiv G N M) ρ).partialTraceRight
  map_add' ρ₁ ρ₂ := by
    ext x y
    simp [Matrix.partialTraceRight_apply, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext x y
    simp [Matrix.partialTraceRight_apply, Finset.mul_sum]

theorem partialTraceLast_apply {G : Type*} [Fintype G] {N M : ℕ}
    (ρ : SystemMat G (N + M)) :
    partialTraceLast G N M ρ =
      (Matrix.reindex (splitConfigEquiv G N M) (splitConfigEquiv G N M) ρ).partialTraceRight := by
  rfl

theorem partialTraceLast_entry {G : Type*} [Fintype G] {N M : ℕ}
    (ρ : SystemMat G (N + M)) (x y : Fin N → G) :
    partialTraceLast G N M ρ x y =
      ∑ m : Fin M → G,
        ρ ((splitConfigEquiv G N M).symm (x, m)) ((splitConfigEquiv G N M).symm (y, m)) := by
  rw [partialTraceLast_apply, Matrix.partialTraceRight_apply]
  rfl

@[simp]
theorem partialTraceLast_tensorMat {G : Type*} [Fintype G] {N M : ℕ}
    (A : SystemMat G N) (B : SystemMat G M) :
    partialTraceLast G N M (tensorMat A B) = B.trace • A := by
  rw [partialTraceLast_apply, tensorMat_def]
  have h : Matrix.reindex (splitConfigEquiv G N M) (splitConfigEquiv G N M)
      (Matrix.reindex (splitConfigEquiv G N M).symm (splitConfigEquiv G N M).symm (A ⊗ₖ B)) =
      A ⊗ₖ B := by
    ext p q; simp
  rw [h, Matrix.partialTraceRight_kronecker]

@[simp]
theorem trace_partialTraceLast {G : Type*} [Fintype G] {N M : ℕ}
    (ρ : SystemMat G (N + M)) :
    (partialTraceLast G N M ρ).trace = ρ.trace := by
  rw [partialTraceLast_apply, Matrix.trace_partialTraceRight]
  rw [Matrix.trace, Matrix.trace, ← (splitConfigEquiv G N M).symm.sum_comp]
  rfl

@[simp]
theorem partialTraceLast_conjTranspose {G : Type*} [Fintype G] {N M : ℕ}
    (ρ : SystemMat G (N + M)) :
    partialTraceLast G N M ρᴴ = (partialTraceLast G N M ρ)ᴴ := by
  rw [partialTraceLast_apply, partialTraceLast_apply, ← Matrix.partialTraceRight_conjTranspose]
  rfl

theorem posSemidef_partialTraceLast {G : Type*} [Fintype G] {N M : ℕ}
    {ρ : SystemMat G (N + M)} (hρ : ρ.PosSemidef) :
    (partialTraceLast G N M ρ).PosSemidef := by
  rw [partialTraceLast_apply]
  exact (hρ.submatrix _).partialTraceRight

theorem partialTraceLast_tensorMat_one_mul {G : Type*} [Fintype G] [DecidableEq G] {N M : ℕ}
    (A : SystemMat G N) (ρ : SystemMat G (N + M)) :
    partialTraceLast G N M (tensorMat A 1 * ρ) = A * partialTraceLast G N M ρ := by
  rw [partialTraceLast_apply, partialTraceLast_apply, ← Matrix.partialTraceRight_kronecker_one_mul]
  congr 1
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, tensorMat_apply,
    Matrix.kroneckerMap_apply, ← (splitConfigEquiv G N M).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem partialTraceLast_mul_tensorMat_one {G : Type*} [Fintype G] [DecidableEq G] {N M : ℕ}
    (ρ : SystemMat G (N + M)) (B : SystemMat G N) :
    partialTraceLast G N M (ρ * tensorMat B 1) = partialTraceLast G N M ρ * B := by
  rw [partialTraceLast_apply, partialTraceLast_apply, ← Matrix.partialTraceRight_mul_kronecker_one]
  congr 1
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, tensorMat_apply,
    Matrix.kroneckerMap_apply, ← (splitConfigEquiv G N M).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The Hilbert-Schmidt adjoint of $A \mapsto A \otimes \mathbf{1}^{(M)}$ is the standard partial
trace $\mathrm{Tr}_{(M)}$ (`qrf.tex:914`). -/
@[simp]
theorem hsAdjoint_tensorRightOne (G : Type*) [Fintype G] [DecidableEq G] (N M : ℕ) :
    hsAdjoint (tensorRightOne G N M) = partialTraceLast G N M := by
  symm
  refine eq_hsAdjoint_of_forall_trace_mul (tensorRightOne G N M) (fun X ↦ by simp) _ fun A ρ ↦ ?_
  rw [tensorRightOne_apply, ← trace_partialTraceLast (tensorMat A 1 * ρ),
    partialTraceLast_tensorMat_one_mul]

end Papers.arxiv_2011_01951
