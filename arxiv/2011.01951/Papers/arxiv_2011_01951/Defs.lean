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

public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Papers.arxiv_2011_01951.HilbertSchmidt
/-!
# $\mathcal{G}$-System Symmetries and Character Eigenbases

This module defines relative-position configurations $|g, \mathbf{h}g\rangle$, the symmetry
postulates and symmetry groups of $N$-particle $\mathcal{G}$-systems over a finite Abelian group
$\mathcal{G}$, the character eigenbasis $\{|\mathbf{h}; \chi\rangle\}$ and its orthogonality and
eigenvalue laws, and the relational / character subspaces of $\mathcal{H}^{\otimes N}$.

## Main declarations

* `Papers.arxiv_2011_01951.relCoord`, `Papers.arxiv_2011_01951.configOfRel`,
  `Papers.arxiv_2011_01951.relTuple`, `Papers.arxiv_2011_01951.relConfigEquiv`:
  interparticle relative coordinates and configuration splitting.
* `Papers.arxiv_2011_01951.globalTransMat`, `Papers.arxiv_2011_01951.condTransMat`,
  `Papers.arxiv_2011_01951.IsGSystemSymmetry`, `Papers.arxiv_2011_01951.IsPhaseSymmetry`:
  global and relation-conditional translations and the $\mathcal{G}$-system symmetry postulates.
* `Papers.arxiv_2011_01951.charState`, `Papers.arxiv_2011_01951.charOrthonormalBasis`:
  orthonormal character eigenbasis $|\mathbf{h}; \chi\rangle$.
* `Papers.arxiv_2011_01951.relSectorSubspace`, `Papers.arxiv_2011_01951.relSectorProj`,
  `Papers.arxiv_2011_01951.charSectorSubspace`, `Papers.arxiv_2011_01951.charSubspace`,
  `Papers.arxiv_2011_01951.physSubspace`: relative-position and character subspaces.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex`): `DefGSystem`, `eqRelationFirstParticle`,
  `eqChi`,
  `EqEigenbasis`, `DefH1`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### Relative-position configurations and $\mathcal{G}$-system symmetries -/

/-- Extended relative coordinate $h_{i-1} \in \mathcal{G}$ for particle `i : Fin N`, with
$h_0 = 1$ at `i = 0` and $h_{i-1}$ from `h : Fin (N - 1) → G` for `i > 0`. -/
def relCoord {N : ℕ} {G : Type*} [One G] (h : Fin (N - 1) → G) (i : Fin N) : G :=
  if hi : i.val = 0 then 1 else h ⟨i.val - 1, by omega⟩

theorem relCoord_def {N : ℕ} {G : Type*} [One G] (h : Fin (N - 1) → G) (i : Fin N) :
    relCoord h i = if hi : i.val = 0 then 1 else h ⟨i.val - 1, by omega⟩ := by
  rfl

@[simp]
theorem relCoord_zero {N : ℕ} [NeZero N] {G : Type*} [One G] (h : Fin (N - 1) → G) :
    relCoord h 0 = 1 := by
  simp [relCoord_def]

@[simp]
theorem relCoord_succ {N : ℕ} {G : Type*} [One G]
    (h : Fin (N - 1) → G) (j : Fin (N - 1)) :
    relCoord h ⟨j.val + 1, by omega⟩ = h j := by
  simp [relCoord_def]

/-- Classical configuration $|g, \mathbf{h}g\rangle = (g, h_1 g, \dots, h_{N-1} g)$ determined by
the first particle's position `g` and interparticle relation tuple `h`. -/
def configOfRel {N : ℕ} {G : Type*} [Mul G] [One G]
    (g : G) (h : Fin (N - 1) → G) : Fin N → G :=
  fun i ↦ relCoord h i * g

theorem configOfRel_def {N : ℕ} {G : Type*} [Mul G] [One G]
    (g : G) (h : Fin (N - 1) → G) :
    configOfRel g h = fun i ↦ relCoord h i * g := by
  rfl

@[simp]
theorem configOfRel_apply {N : ℕ} {G : Type*} [Mul G] [One G]
    (g : G) (h : Fin (N - 1) → G) (i : Fin N) :
    configOfRel g h i = relCoord h i * g := by
  rfl

theorem configOfRel_zero {N : ℕ} [NeZero N] {G : Type*} [MulOneClass G]
    (g : G) (h : Fin (N - 1) → G) :
    configOfRel g h 0 = g := by
  simp

/-- The interparticle relation tuple $\mathbf{h} \in \mathcal{G}^{N-1}$ of an $N$-particle
configuration `x`, defined relative to the first particle by $h_j = x_{j+1} x_0^{-1}$. -/
def relTuple {N : ℕ} [NeZero N] {G : Type*} [Group G] (x : Fin N → G) : Fin (N - 1) → G :=
  fun j ↦ x ⟨j.val + 1, by omega⟩ * (x 0)⁻¹

theorem relTuple_def {N : ℕ} [NeZero N] {G : Type*} [Group G] (x : Fin N → G) :
    relTuple x = fun j ↦ x ⟨j.val + 1, by omega⟩ * (x 0)⁻¹ := by
  rfl

@[simp]
theorem relTuple_apply {N : ℕ} [NeZero N] {G : Type*} [Group G]
    (x : Fin N → G) (j : Fin (N - 1)) :
    relTuple x j = x ⟨j.val + 1, by omega⟩ * (x 0)⁻¹ := by
  rfl

@[simp]
theorem relCoord_relTuple_mul_zero {N : ℕ} [NeZero N] {G : Type*} [Group G]
    (x : Fin N → G) (i : Fin N) :
    relCoord (relTuple x) i * x 0 = x i := by
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0; simp
  · simp only [relCoord_def, hi, ↓reduceDIte, relTuple_apply]
    have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp only; omega)
    rw [hi', inv_mul_cancel_right]

@[simp]
theorem configOfRel_zero_relTuple {N : ℕ} [NeZero N] {G : Type*} [Group G] (x : Fin N → G) :
    configOfRel (x 0) (relTuple x) = x := by
  ext i; exact relCoord_relTuple_mul_zero x i

@[simp]
theorem relTuple_configOfRel {N : ℕ} [NeZero N] {G : Type*} [Group G]
    (g : G) (h : Fin (N - 1) → G) :
    relTuple (configOfRel g h) = h := by
  ext j; simp [mul_assoc]

@[simp]
theorem configOfRel_eq_iff {N : ℕ} [NeZero N] {G : Type*} [Group G]
    {g₁ g₂ : G} {h₁ h₂ : Fin (N - 1) → G} :
    configOfRel g₁ h₁ = configOfRel g₂ h₂ ↔ g₁ = g₂ ∧ h₁ = h₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hg : g₁ = g₂ := by simpa using congrFun heq 0
  subst hg
  refine ⟨rfl, ?_⟩
  simpa using congrArg relTuple heq

@[simp]
theorem relTuple_smul_right {N : ℕ} [NeZero N] {G : Type*} [CommGroup G]
    (g : G) (x : Fin N → G) :
    relTuple (fun i ↦ g * x i) = relTuple x := by
  ext j
  simp only [relTuple_apply, mul_inv_rev]
  calc
    g * x ⟨j.val + 1, _⟩ * ((x 0)⁻¹ * g⁻¹)
      = x ⟨j.val + 1, _⟩ * (x 0)⁻¹ * (g * g⁻¹) := by ac_rfl
    _ = x ⟨j.val + 1, _⟩ * (x 0)⁻¹ := by simp

/-- Bijection between `G × (Fin (N - 1) → G)` and `Fin N → G`. -/
def relConfigEquiv (G : Type*) [Group G] (N : ℕ) [NeZero N] :
    G × (Fin (N - 1) → G) ≃ (Fin N → G) where
  toFun p := configOfRel p.1 p.2
  invFun x := (x 0, relTuple x)
  left_inv p := by
    ext
    · simp
    · exact congrFun (relTuple_configOfRel p.1 p.2) _
  right_inv x := configOfRel_zero_relTuple x

/-- Global translation operator $U_g^{\otimes N}$ acting by
$|\mathbf{x}\rangle \mapsto |g\mathbf{x}\rangle$. -/
noncomputable def globalTransMat (G : Type*) [Group G] (N : ℕ) (g : G) : SystemMat G N :=
  permMat (Equiv.piCongrRight fun _ : Fin N ↦ Equiv.mulLeft g)

theorem globalTransMat_def (G : Type*) [Group G] (N : ℕ) (g : G) :
    globalTransMat G N g = permMat (Equiv.piCongrRight fun _ : Fin N ↦ Equiv.mulLeft g) := by
  rfl

@[simp]
theorem toEuclideanLin_globalTransMat_configKet {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {N : ℕ} (g : G) (x : Fin N → G) :
    Matrix.toEuclideanLin (globalTransMat G N g) (configKet x) = configKet (fun i ↦ g * x i) := by
  rw [globalTransMat_def, toEuclideanLin_permMat_configKet]
  rfl

theorem toEuclideanLin_globalTransMat_configOfRel {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (g g' : G) (h : Fin (N - 1) → G) :
    Matrix.toEuclideanLin (globalTransMat G N g) (configKet (configOfRel g' h)) =
      configKet (configOfRel (g * g') h) := by
  rw [toEuclideanLin_globalTransMat_configKet]
  congr 1; ext i; simp [configOfRel_apply, mul_left_comm]

@[simp]
theorem globalTransMat_one (G : Type*) [Group G] [DecidableEq G] (N : ℕ) :
    globalTransMat G N 1 = 1 := by
  have h : (Equiv.piCongrRight fun _ : Fin N ↦ Equiv.mulLeft (1 : G)) =
      Equiv.refl (Fin N → G) := by
    ext x i; simp
  rw [globalTransMat_def, h, permMat_one]

theorem globalTransMat_mul (G : Type*) [Group G] [Fintype G] (N : ℕ) (g₁ g₂ : G) :
    globalTransMat G N (g₁ * g₂) = globalTransMat G N g₁ * globalTransMat G N g₂ := by
  have h : (Equiv.piCongrRight fun _ : Fin N ↦ Equiv.mulLeft (g₁ * g₂)) =
      (Equiv.piCongrRight fun _ : Fin N ↦ Equiv.mulLeft g₂).trans
        (Equiv.piCongrRight fun _ : Fin N ↦ Equiv.mulLeft g₁) := by
    ext x i; simp [mul_assoc]
  rw [globalTransMat_def, globalTransMat_def, globalTransMat_def, h, permMat_trans]

@[simp]
theorem globalTransMat_conjTranspose (G : Type*) [Group G] (N : ℕ) (g : G) :
    (globalTransMat G N g)ᴴ = globalTransMat G N g⁻¹ := by
  have h : (Equiv.piCongrRight fun _ : Fin N ↦ Equiv.mulLeft g).symm =
      (Equiv.piCongrRight fun _ : Fin N ↦ Equiv.mulLeft g⁻¹) := by
    ext x i; simp
  rw [globalTransMat_def, permMat_conjTranspose, h, globalTransMat_def]

theorem globalTransMat_mem_unitaryGroup (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (N : ℕ) (g : G) :
    globalTransMat G N g ∈ Matrix.unitaryGroup (Fin N → G) ℂ :=
  permMat_mem_unitaryGroup _

/-- Relation-conditional global translation $\bigoplus_{\mathbf{h} \in \mathcal{G}^{N-1}}
U_{f(\mathbf{h})}^{\otimes N}$ translating each relative sector $\mathcal{H}_{\mathbf{h}}$ by
$f(\mathbf{h}) \in \mathcal{G}$. -/
noncomputable def condTransMat {G : Type*} [CommGroup G] {N : ℕ} [NeZero N]
    (f : (Fin (N - 1) → G) → G) : SystemMat G N :=
  permMat
    { toFun := fun x i ↦ f (relTuple x) * x i
      invFun := fun x i ↦ (f (relTuple x))⁻¹ * x i
      left_inv := fun x ↦ by simp only [relTuple_smul_right]; ext i; simp
      right_inv := fun x ↦ by simp only [relTuple_smul_right]; ext i; simp }

theorem condTransMat_def {G : Type*} [CommGroup G] {N : ℕ} [NeZero N]
    (f : (Fin (N - 1) → G) → G) :
    condTransMat f = permMat
      { toFun := fun x i ↦ f (relTuple x) * x i
        invFun := fun x i ↦ (f (relTuple x))⁻¹ * x i
        left_inv := fun x ↦ by simp only [relTuple_smul_right]; ext i; simp
        right_inv := fun x ↦ by simp only [relTuple_smul_right]; ext i; simp } := by
  rfl

@[simp]
theorem toEuclideanLin_condTransMat_configKet {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (f : (Fin (N - 1) → G) → G) (x : Fin N → G) :
    Matrix.toEuclideanLin (condTransMat f) (configKet x) =
      configKet (fun i ↦ f (relTuple x) * x i) := by
  rw [condTransMat_def, toEuclideanLin_permMat_configKet]
  rfl

theorem toEuclideanLin_condTransMat_configOfRel {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (f : (Fin (N - 1) → G) → G)
    (g : G) (h : Fin (N - 1) → G) :
    Matrix.toEuclideanLin (condTransMat f) (configKet (configOfRel g h)) =
      configKet (configOfRel (f h * g) h) := by
  rw [toEuclideanLin_condTransMat_configKet, relTuple_configOfRel]
  congr 1; ext i; simp [configOfRel_apply, mul_left_comm]

theorem condTransMat_const {G : Type*} [CommGroup G] {N : ℕ} [NeZero N] (g : G) :
    condTransMat (fun _ : Fin (N - 1) → G ↦ g) = globalTransMat G N g := by
  rw [condTransMat_def, globalTransMat_def]
  congr 1

@[simp]
theorem condTransMat_one {G : Type*} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] :
    condTransMat (1 : (Fin (N - 1) → G) → G) = 1 := by
  rw [show (1 : (Fin (N - 1) → G) → G) = fun _ ↦ (1 : G) from rfl, condTransMat_const,
    globalTransMat_one]

theorem condTransMat_mul {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    (f₁ f₂ : (Fin (N - 1) → G) → G) :
    condTransMat (f₁ * f₂) = condTransMat f₁ * condTransMat f₂ := by
  rw [condTransMat_def, condTransMat_def, condTransMat_def, ← permMat_trans]
  congr 1; ext x i; simp [relTuple_smul_right, mul_assoc]

@[simp]
theorem condTransMat_conjTranspose {G : Type*} [CommGroup G] {N : ℕ} [NeZero N]
    (f : (Fin (N - 1) → G) → G) :
    (condTransMat f)ᴴ = condTransMat f⁻¹ := by
  rw [condTransMat_def, permMat_conjTranspose, condTransMat_def]
  congr 1; ext x i; rfl

theorem condTransMat_mem_unitaryGroup {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (f : (Fin (N - 1) → G) → G) :
    condTransMat f ∈ Matrix.unitaryGroup (Fin N → G) ℂ :=
  permMat_mem_unitaryGroup _

/-- Symmetry transformation of an $N$-particle $\mathcal{G}$-system: a unitary matrix
$U \in \mathcal{U}(\mathcal{H}^{\otimes N})$ satisfying the three operational postulates:
(1) classical configurations map to classical configurations,
(2) relative positions $\mathbf{h}$ are preserved on classical configurations, and
(3) global $\mathcal{G}$-translation relations between classical configurations are preserved. -/
def IsGSystemSymmetry {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ}
    (U : SystemMat G N) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin N → G) ℂ ∧
  (∀ x : Fin N → G, ∃ x' : Fin N → G,
    Matrix.toEuclideanLin U (configKet x) = configKet x') ∧
  (∀ (g : G) (h : Fin (N - 1) → G), ∃ g' : G,
    Matrix.toEuclideanLin U (configKet (configOfRel g h)) = configKet (configOfRel g' h)) ∧
  (∀ (g : G) (x j : Fin N → G),
    configKet x = Matrix.toEuclideanLin (globalTransMat G N g) (configKet j) →
    Matrix.toEuclideanLin U (configKet x) =
      Matrix.toEuclideanLin (globalTransMat G N g) (Matrix.toEuclideanLin U (configKet j)))

theorem isGSystemSymmetry_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (U : SystemMat G N) :
    IsGSystemSymmetry U ↔
      U ∈ Matrix.unitaryGroup (Fin N → G) ℂ ∧
      (∀ x : Fin N → G, ∃ x' : Fin N → G,
        Matrix.toEuclideanLin U (configKet x) = configKet x') ∧
      (∀ (g : G) (h : Fin (N - 1) → G), ∃ g' : G,
        Matrix.toEuclideanLin U (configKet (configOfRel g h)) = configKet (configOfRel g' h)) ∧
      (∀ (g : G) (x j : Fin N → G),
        configKet x = Matrix.toEuclideanLin (globalTransMat G N g) (configKet j) →
        Matrix.toEuclideanLin U (configKet x) =
          Matrix.toEuclideanLin (globalTransMat G N g)
            (Matrix.toEuclideanLin U (configKet j))) := by
  rfl

theorem isGSystemSymmetry_condTransMat {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (f : (Fin (N - 1) → G) → G) :
    IsGSystemSymmetry (condTransMat f) := by
  rw [isGSystemSymmetry_def]
  refine ⟨condTransMat_mem_unitaryGroup f, ?_, ?_, ?_⟩
  · intro x; exact ⟨_, toEuclideanLin_condTransMat_configKet f x⟩
  · intro g h; exact ⟨f h * g, toEuclideanLin_condTransMat_configOfRel f g h⟩
  · intro g x j hxj
    have hx : x = fun i ↦ g * j i :=
      configKet_injective (hxj.trans (toEuclideanLin_globalTransMat_configKet g j))
    subst hx
    rw [toEuclideanLin_condTransMat_configKet, toEuclideanLin_condTransMat_configKet,
      toEuclideanLin_globalTransMat_configKet, relTuple_smul_right]
    congr 1; ext i; ac_rfl

theorem isGSystemSymmetry_globalTransMat {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (g : G) :
    IsGSystemSymmetry (globalTransMat G N g) := by
  rw [← condTransMat_const]
  exact isGSystemSymmetry_condTransMat _

/-- Unitary symmetry up to a global phase $e^{i\theta} \in \mathrm{U}(1)$, i.e. membership in
$\mathcal{U}_{\mathrm{sym}}^* = \mathcal{U}_{\mathrm{sym}} \times \mathrm{U}(1)$. -/
def IsPhaseSymmetry {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ}
    (U : SystemMat G N) : Prop :=
  ∃ V : SystemMat G N, IsGSystemSymmetry V ∧ ∃ θ : ℝ, U = Complex.exp (θ * Complex.I) • V

theorem isPhaseSymmetry_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (U : SystemMat G N) :
    IsPhaseSymmetry U ↔
      ∃ V : SystemMat G N, IsGSystemSymmetry V ∧ ∃ θ : ℝ, U = Complex.exp (θ * Complex.I) • V := by
  rfl

/-- Membership in $\mathcal{G}_{\mathrm{sym}} =
\{ U \bullet U^\dagger \mid U \in \mathcal{U}_{\mathrm{sym}} \}$. -/
def IsSymmetryChannel {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ}
    (Φ : SystemMat G N →ₗ[ℂ] SystemMat G N) : Prop :=
  ∃ U : SystemMat G N, IsGSystemSymmetry U ∧ Φ = conjChannel U

theorem isSymmetryChannel_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (Φ : SystemMat G N →ₗ[ℂ] SystemMat G N) :
    IsSymmetryChannel Φ ↔ ∃ U : SystemMat G N, IsGSystemSymmetry U ∧ Φ = conjChannel U := by
  rfl

/-- Membership in $\{ U_g^{\otimes N} \bullet (U_g^{\otimes N})^\dagger \mid g \in \mathcal{G} \}
\subseteq \mathcal{G}_{\mathrm{sym}}$. -/
def IsGlobalTransChannel {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (Φ : SystemMat G N →ₗ[ℂ] SystemMat G N) : Prop :=
  ∃ g : G, Φ = conjChannel (globalTransMat G N g)

theorem isGlobalTransChannel_def {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (Φ : SystemMat G N →ₗ[ℂ] SystemMat G N) :
    IsGlobalTransChannel Φ ↔ ∃ g : G, Φ = conjChannel (globalTransMat G N g) := by
  rfl

/-- Finite-type instance on the symmetry unitary group $\mathcal{U}_{\mathrm{sym}}$. -/
noncomputable instance instFintypeSymmetrySubtype {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} : Fintype {U : SystemMat G N // IsGSystemSymmetry U} := by
  let φ : {U : SystemMat G N // IsGSystemSymmetry U} → (Fin N → G) → (Fin N → G) :=
    fun U x ↦ (((isGSystemSymmetry_def U.1).mp U.2).2.1 x).choose
  refine @Fintype.ofFinite _ (Finite.of_injective φ ?_)
  intro U₁ U₂ h
  ext x y
  have h1 := (((isGSystemSymmetry_def U₁.1).mp U₁.2).2.1 y).choose_spec
  have h2 := (((isGSystemSymmetry_def U₂.1).mp U₂.2).2.1 y).choose_spec
  have hxy : φ U₁ y = φ U₂ y := congrFun h y
  have heq : Matrix.toEuclideanLin U₁.1 (configKet y) =
      Matrix.toEuclideanLin U₂.1 (configKet y) := by
    rw [h1, h2]; exact congrArg configKet hxy
  have hy : (U₁.1 *ᵥ (configKet y).ofLp) x = (U₂.1 *ᵥ (configKet y).ofLp) x :=
    congrArg (fun v : SystemSpace G N ↦ v x) heq
  simpa [Matrix.mulVec, dotProduct, configKet_apply] using hy

theorem isGSystemSymmetry_conjTranspose {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {U : SystemMat G N} (hU : IsGSystemSymmetry U) :
    IsGSystemSymmetry Uᴴ := by
  rcases (isGSystemSymmetry_def U).mp hU with ⟨hunit, h1, h2, h3⟩
  have hUstar : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hunit
  have hinv_ket : ∀ x y : Fin N → G,
      Matrix.toEuclideanLin U (configKet x) = configKet y →
      Matrix.toEuclideanLin Uᴴ (configKet y) = configKet x := by
    intro x y hxy
    have hstep := congrArg (Matrix.toEuclideanLin Uᴴ) hxy
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply,
      ← Matrix.toLin_mul, hUstar, Matrix.toLin_one, LinearMap.id_apply] at hstep
    exact hstep.symm
  have hbij : Function.Bijective (fun x : Fin N → G ↦ (h1 x).choose) := by
    refine Finite.injective_iff_bijective.mp fun x₁ x₂ hx ↦ configKet_injective ?_
    rw [← hinv_ket _ _ (h1 x₁).choose_spec, hx, hinv_ket _ _ (h1 x₂).choose_spec]
  have hunit' : Uᴴ ∈ Matrix.unitaryGroup (Fin N → G) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hUstar
  rw [isGSystemSymmetry_def]
  refine ⟨hunit', ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hbij.2 y
    exact ⟨x, hinv_ket x _ (h1 x).choose_spec⟩
  · intro g h
    have hsec : Function.Bijective (fun a : G ↦ (h2 a h).choose) := by
      refine Finite.injective_iff_bijective.mp fun a₁ a₂ ha ↦ ?_
      have heq : configKet (configOfRel a₁ h) = configKet (configOfRel a₂ h) := by
        rw [← hinv_ket _ _ (h2 a₁ h).choose_spec, ha, hinv_ket _ _ (h2 a₂ h).choose_spec]
      exact ((configOfRel_eq_iff).mp (configKet_injective heq)).1
    obtain ⟨a, rfl⟩ := hsec.2 g
    exact ⟨a, hinv_ket _ _ (h2 a h).choose_spec⟩
  · intro g x j hxj
    obtain ⟨x₀, rfl⟩ := hbij.2 x
    obtain ⟨j₀, rfl⟩ := hbij.2 j
    have hx₀ := (h1 x₀).choose_spec
    have hj₀ := (h1 j₀).choose_spec
    have hgx : (h1 x₀).choose = fun i ↦ g * (h1 j₀).choose i :=
      configKet_injective (hxj.trans (toEuclideanLin_globalTransMat_configKet g _))
    have hstep := h3 g (fun i ↦ g * j₀ i) j₀
      (toEuclideanLin_globalTransMat_configKet g j₀).symm
    rw [hj₀, toEuclideanLin_globalTransMat_configKet, ← hgx] at hstep
    have hxj₀ : x₀ = fun i ↦ g * j₀ i := configKet_injective
      ((hinv_ket _ _ hx₀).symm.trans (hinv_ket _ _ hstep))
    rw [hinv_ket _ _ hx₀, hinv_ket _ _ hj₀, toEuclideanLin_globalTransMat_configKet, hxj₀]

/-! ### Relative sectors, character eigenbasis, subspaces, projectors, and subalgebras -/

/-- Finite-type instance on multiplicative characters `MulChar G ℂ`. -/
noncomputable scoped instance instFintypeMulCharComplex {G : Type*} [CommGroup G] [Fintype G] :
    Fintype (MulChar G ℂ) :=
  Fintype.ofFinite _

/-- The relative-position sector $\mathcal{H}_{\mathbf{h}} =
\mathrm{span}\{|g, \mathbf{h}g\rangle \mid g \in \mathcal{G}\}$. -/
noncomputable def relSectorSubspace {G : Type*} [CommGroup G] {N : ℕ}
    (h : Fin (N - 1) → G) : Submodule ℂ (SystemSpace G N) :=
  Submodule.span ℂ (Set.range fun g : G ↦ configKet (configOfRel g h))

theorem relSectorSubspace_def {G : Type*} [CommGroup G] {N : ℕ} (h : Fin (N - 1) → G) :
    relSectorSubspace h =
      Submodule.span ℂ (Set.range fun g : G ↦ configKet (configOfRel g h)) := by
  rfl

/-- Orthogonal projector $\Pi_{\mathbf{h}} = \sum_{g \in \mathcal{G}}
|g, \mathbf{h}g\rangle\langle g, \mathbf{h}g|$ onto $\mathcal{H}_{\mathbf{h}}$. -/
noncomputable def relSectorProj {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) : SystemMat G N :=
  ∑ g : G, ketBra (configKet (configOfRel g h)) (configKet (configOfRel g h))

theorem relSectorProj_def {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) :
    relSectorProj h =
      ∑ g : G, ketBra (configKet (configOfRel g h)) (configKet (configOfRel g h)) := by
  rfl

/-- Character eigenstate $|\mathbf{h}; \chi\rangle =
\frac{1}{\sqrt{|\mathcal{G}|}} \sum_{g \in \mathcal{G}} \chi(g^{-1}) |g, \mathbf{h}g\rangle$. -/
noncomputable def charState {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) (χ : MulChar G ℂ) : SystemSpace G N :=
  ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
    ∑ g : G, χ g⁻¹ • configKet (configOfRel g h)

theorem charState_def {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) (χ : MulChar G ℂ) :
    charState h χ =
      ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
        ∑ g : G, χ g⁻¹ • configKet (configOfRel g h) := by
  rfl

theorem inner_charState {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (h₁ h₂ : Fin (N - 1) → G) (χ₁ χ₂ : MulChar G ℂ)
    [Decidable (h₁ = h₂ ∧ χ₁ = χ₂)] :
    ⟪charState h₁ χ₁, charState h₂ χ₂⟫_ℂ =
      if h₁ = h₂ ∧ χ₁ = χ₂ then 1 else 0 := by
  classical
  rw [charState_def, charState_def, inner_smul_left, inner_smul_right, sum_inner]
  have hsum : (∑ g₁ : G, ⟪χ₁ g₁⁻¹ • configKet (configOfRel g₁ h₁),
      ∑ g₂ : G, χ₂ g₂⁻¹ • configKet (configOfRel g₂ h₂)⟫_ℂ) =
      if h₁ = h₂ then ∑ g : G, (χ₁⁻¹ * χ₂) g⁻¹ else 0 := by
    by_cases hh : h₁ = h₂
    · subst hh
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single g₁]
      · rw [inner_smul_left, inner_smul_right, inner_configKet_self, mul_one,
          ← RCLike.star_def, MulChar.star_apply_complex, MulChar.mul_apply]
      · intro g₂ _ hg₂
        have hne : configOfRel g₁ h₁ ≠ configOfRel g₂ h₁ := fun hc ↦
          hg₂ ((configOfRel_eq_iff.mp hc).1.symm)
        rw [inner_smul_left, inner_smul_right, inner_configKet_of_ne hne, mul_zero, mul_zero]
      · simp
    · simp only [hh, ↓reduceIte]
      refine Finset.sum_eq_zero fun g₁ _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun g₂ _ ↦ ?_
      have hne : configOfRel g₁ h₁ ≠ configOfRel g₂ h₂ := fun hc ↦
        hh ((configOfRel_eq_iff.mp hc).2)
      rw [inner_smul_left, inner_smul_right, inner_configKet_of_ne hne, mul_zero, mul_zero]
  rw [hsum]
  by_cases hh : h₁ = h₂
  · subst hh
    by_cases hχ : χ₁ = χ₂
    · subst hχ
      simp only [and_self, ↓reduceIte, inv_mul_cancel]
      have h1 : (∑ g : G, (1 : MulChar G ℂ) g⁻¹) = (Fintype.card G : ℂ) := by
        calc
          (∑ g : G, (1 : MulChar G ℂ) g⁻¹) = ∑ _ : G, (1 : ℂ) :=
            Finset.sum_congr rfl fun g _ ↦ MulChar.one_apply (Group.isUnit g⁻¹)
          _ = (Fintype.card G : ℂ) := by simp
      rw [h1]
      have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have hsq : (Real.sqrt (Fintype.card G) : ℂ) * (Real.sqrt (Fintype.card G) : ℂ) =
          (Fintype.card G : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt hpos.le
      simp only [map_inv₀, Complex.conj_ofReal]
      calc
        (Real.sqrt (Fintype.card G) : ℂ)⁻¹ *
            ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ * (Fintype.card G : ℂ))
          = ((Real.sqrt (Fintype.card G) : ℂ) * (Real.sqrt (Fintype.card G) : ℂ))⁻¹ *
              (Fintype.card G : ℂ) := by ring
        _ = 1 := by rw [hsq]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · simp only [true_and, hχ, ↓reduceIte]
      have hbij : (∑ g : G, (χ₁⁻¹ * χ₂) g⁻¹) = ∑ g : G, (χ₁⁻¹ * χ₂) g :=
        Equiv.sum_comp (Equiv.inv G) fun g ↦ (χ₁⁻¹ * χ₂) g
      have hne1 : χ₁⁻¹ * χ₂ ≠ 1 := by
        intro heq
        apply hχ
        calc
          χ₁ = χ₁ * 1 := (mul_one χ₁).symm
          _ = χ₁ * (χ₁⁻¹ * χ₂) := by rw [heq]
          _ = (χ₁ * χ₁⁻¹) * χ₂ := (mul_assoc _ _ _).symm
          _ = χ₂ := by rw [mul_comm χ₁ χ₁⁻¹, MulChar.inv_mul, one_mul]
      simp only [hbij, MulChar.sum_eq_zero_of_ne_one hne1, mul_zero]
  · simp [hh]

theorem inner_charState_self {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    (h : Fin (N - 1) → G) (χ : MulChar G ℂ) :
    ⟪charState h χ, charState h χ⟫_ℂ = 1 := by
  classical
  rw [inner_charState]; simp

theorem inner_charState_of_ne {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    {h₁ h₂ : Fin (N - 1) → G} {χ₁ χ₂ : MulChar G ℂ} (hne : h₁ ≠ h₂ ∨ χ₁ ≠ χ₂) :
    ⟪charState h₁ χ₁, charState h₂ χ₂⟫_ℂ = 0 := by
  classical
  rw [inner_charState]
  rcases hne with hh | hχ
  · simp [hh]
  · simp [hχ]

@[simp]
theorem norm_charState {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    (h : Fin (N - 1) → G) (χ : MulChar G ℂ) :
    ‖charState h χ‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_charState_self]
  simp

@[simp]
theorem toEuclideanLin_globalTransMat_charState {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (g : G) (h : Fin (N - 1) → G) (χ : MulChar G ℂ) :
    Matrix.toEuclideanLin (globalTransMat G N g) (charState h χ) =
      χ g • charState h χ := by
  rw [charState_def, map_smul, map_sum, smul_comm]
  congr 1
  calc
    (∑ g' : G, Matrix.toEuclideanLin (globalTransMat G N g)
        (χ g'⁻¹ • configKet (configOfRel g' h)))
      = ∑ g' : G, χ g'⁻¹ • configKet (configOfRel (g * g') h) := by
          refine Finset.sum_congr rfl fun g' _ ↦ ?_
          rw [map_smul, toEuclideanLin_globalTransMat_configOfRel]
    _ = ∑ k : G, χ (g⁻¹ * k)⁻¹ • configKet (configOfRel k h) := by
          refine (Equiv.sum_comp (Equiv.mulLeft g⁻¹)
            (fun g' ↦ χ g'⁻¹ • configKet (configOfRel (g * g') h))).symm.trans ?_
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Equiv.mulLeft]
    _ = χ g • ∑ k : G, χ k⁻¹ • configKet (configOfRel k h) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul]
          congr 1
          rw [mul_inv_rev, inv_inv, map_mul, mul_comm]

@[simp]
theorem toEuclideanLin_condTransMat_charState {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (f : (Fin (N - 1) → G) → G)
    (h : Fin (N - 1) → G) (χ : MulChar G ℂ) :
    Matrix.toEuclideanLin (condTransMat f) (charState h χ) =
      χ (f h) • charState h χ := by
  rw [← toEuclideanLin_globalTransMat_charState (f h) h χ, charState_def, map_smul, map_smul,
    map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, map_smul, toEuclideanLin_condTransMat_configOfRel,
    toEuclideanLin_globalTransMat_configOfRel]

/-- The dual character group $\hat{\mathcal{G}} = \mathrm{MulChar}(G, \mathbb{C})$ of a finite
Abelian group $G$ has cardinality $|\hat{\mathcal{G}}| = |G|$. -/
@[scoped simp]
theorem card_mulChar_complex (G : Type*) [CommGroup G] [Fintype G] :
    Fintype.card (MulChar G ℂ) = Fintype.card G := by
  have : NeZero (Monoid.exponent Gˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex (Monoid.exponent Gˣ)
  rw [← Nat.card_eq_fintype_card, MulChar.natCard_eq_natCard_units,
    Nat.card_congr toUnits.toEquiv.symm, Nat.card_eq_fintype_card]

/-- Orthonormal basis $\{|\mathbf{h}; \chi\rangle\}_{(\mathbf{h}, \chi) \in
\mathcal{G}^{N-1} \times \hat{\mathcal{G}}}$ of $\mathcal{H}^{\otimes N}$. -/
noncomputable def charOrthonormalBasis (G : Type*) [CommGroup G] [Fintype G]
    (N : ℕ) [NeZero N] :
    OrthonormalBasis ((Fin (N - 1) → G) × MulChar G ℂ) ℂ (SystemSpace G N) := by
  classical
  have hon : Orthonormal ℂ (fun p : (Fin (N - 1) → G) × MulChar G ℂ ↦ charState p.1 p.2) := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [inner_charState]
    simp [Prod.ext_iff]
  have hcard : Fintype.card ((Fin (N - 1) → G) × MulChar G ℂ) =
      Module.finrank ℂ (SystemSpace G N) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_mulChar_complex,
      finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, ← pow_succ]
    congr 1
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    omega
  refine OrthonormalBasis.mk hon ?_
  have hB := (basisOfOrthonormalOfCardEqFinrank hon hcard).span_eq
  rw [coe_basisOfOrthonormalOfCardEqFinrank] at hB
  exact hB.ge

@[simp]
theorem charOrthonormalBasis_apply {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    (p : (Fin (N - 1) → G) × MulChar G ℂ) :
    charOrthonormalBasis G N p = charState p.1 p.2 := by
  classical
  simp [charOrthonormalBasis]

/-- One-dimensional joint eigenspace $\mathcal{H}_{\mathbf{h}; \chi} =
\mathbb{C} \cdot |\mathbf{h}; \chi\rangle$. -/
noncomputable def charSectorSubspace {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) (χ : MulChar G ℂ) : Submodule ℂ (SystemSpace G N) :=
  ℂ ∙ charState h χ

/-- Isotypic character subspace $\mathcal{H}_\chi =
\mathrm{span}\{|\mathbf{h}; \chi\rangle \mid \mathbf{h} \in \mathcal{G}^{N-1}\}$. -/
noncomputable def charSubspace (G : Type*) [CommGroup G] [Fintype G] (N : ℕ)
    (χ : MulChar G ℂ) : Submodule ℂ (SystemSpace G N) :=
  Submodule.span ℂ (Set.range fun h : Fin (N - 1) → G ↦ charState h χ)

theorem charSubspace_def (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) (χ : MulChar G ℂ) :
    charSubspace G N χ =
      Submodule.span ℂ (Set.range fun h : Fin (N - 1) → G ↦ charState h χ) := by
  rfl

/-- The relational (physical) Hilbert space
$\mathcal{H}_{\mathrm{phys}} = \mathrm{span}\{|\mathbf{h}; \mathbf{1}\rangle \mid
\mathbf{h} \in \mathcal{G}^{N-1}\} \subseteq \mathcal{H}^{\otimes N}$. -/
noncomputable def physSubspace (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    Submodule ℂ (SystemSpace G N) :=
  charSubspace G N 1

theorem physSubspace_def (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    physSubspace G N =
      Submodule.span ℂ (Set.range fun h : Fin (N - 1) → G ↦ charState h 1) := by
  rfl

end Papers.arxiv_2011_01951
