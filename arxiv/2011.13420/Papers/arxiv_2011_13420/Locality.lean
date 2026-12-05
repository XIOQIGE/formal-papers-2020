module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13420.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Level-$p$ QAOA Locality and $T$-Typical Uniformity

Formalization of the level-$p$ QAOA locality and $T$-typical uniformity arguments in
Section 3 (`main.tex:574-601`) of `arXiv:2011.13420`:

- General finite-graph level-$p$ QAOA unitary `graphQaoaUnitary`, state `graphQaoaState`, and
  edge expectation `graphEdgeExpect`, agreeing with `qaoaEnergy` on `Fin n` and equivariant
  under graph isomorphisms (`graphEdgeExpect_congr`).
- Exact Heisenberg light-cone locality (`heisenberg_locality`): conjugating an observable
  supported on `S` by level-$p$ QAOA depends solely on the induced subgraph on the $p$-ball
  `ballVerts G p S`, proving `graphEdgeExpect p G k u v β γ = graphEdgeExpect p (N_p(u, v)) ...`
  (`main.tex:580`).
- Eccentricity characterization of the central edge of `regularEdgeTree p d` (`d ≥ 2`), showing
  that every graph isomorphism `N_p(u, v) ≃g T_{p,d}` maps `{u, v}` onto the central edge, so
  `graphEdgeExpect` equals the universal tree function `treeLocalExpect p d k β γ`
  (`C_T(θ)`, `main.tex:588-589`).
- Uniform $T$-typical energy approximation (`abs_qaoaEnergy_sub_treeLocalExpect_le`,
  `eq:universalbndctnb`), anglewise uniformity (`abs_qaoaEnergy_sub_lt_of_isTTypical`,
  `eq:gonetwotheta`), and maximum-energy uniformity (`abs_maxQaoaEnergy_sub_lt_of_isTTypical`,
  `eq:uniform_bound2`, `main.tex:585-601`).
-/

public section

namespace Papers.arxiv_2011_13420

open Complex Matrix SimpleGraph
open scoped BigOperators Matrix

universe u

/-! ### General Finite-Vertex Level-$p$ QAOA and Isomorphism Equivariance -/

/-- Tensor power `A^{\otimes V}` on an arbitrary finite vertex type `V`. -/
def tensorPowV (V : Type*) [Fintype V] {k : ℕ} (A : Matrix (ZMod k) (ZMod k) ℂ) :
    Matrix (V → ZMod k) (V → ZMod k) ℂ :=
  Matrix.of fun x y ↦ ∏ v : V, A (x v) (y v)

/-- Uniform superposition state `|+^V⟩` on an arbitrary finite vertex type `V`. -/
noncomputable def plusPowVecV (V : Type*) [Fintype V] (k : ℕ) : (V → ZMod k) → ℂ :=
  fun x ↦ ∏ v : V, plusVec k (x v)

/-- Diagonal MAX-$k$-CUT phase separator `e^{-i γ C(G)}` on any finite vertex type `V`. -/
noncomputable def graphPhaseSep {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (γ : ℝ) :
    Matrix (V → ZMod k) (V → ZMod k) ℂ :=
  Matrix.diagonal fun x ↦ Complex.exp (-I * (γ : ℂ) * (kCutCost G k x : ℂ))

/-- Level-$p$ MAX-$k$-CUT QAOA unitary on any finite graph `G : SimpleGraph V`. -/
noncomputable def graphQaoaUnitary (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    Matrix (V → ZMod k) (V → ZMod k) ℂ :=
  match p with
  | 0 => 1
  | p' + 1 =>
    tensorPowV V (mixerB k (β (Fin.last p'))) *
      graphPhaseSep G k (γ (Fin.last p')) *
      graphQaoaUnitary p' G k (fun t ↦ β t.castSucc) (fun t ↦ γ t.castSucc)

/-- Level-$p$ MAX-$k$-CUT QAOA state `|ψ_G(β, γ)⟩` on any finite graph `G : SimpleGraph V`. -/
noncomputable def graphQaoaState (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    (V → ZMod k) → ℂ :=
  graphQaoaUnitary p G k β γ *ᵥ plusPowVecV V k

/-- Single-edge projector `C_{u,v} = I - \Pi_{u,v}(0)` on `V → ZMod k`. -/
def graphEdgeTerm {V : Type*} [Fintype V] (k : ℕ) (u v : V) :
    Matrix (V → ZMod k) (V → ZMod k) ℂ :=
  Matrix.diagonal fun x ↦ by classical exact if x u ≠ x v then 1 else 0

/-- Local edge expectation `⟨ψ_G(β, γ) | C_{u,v} | ψ_G(β, γ)⟩` (`main.tex:577`). -/
noncomputable def graphEdgeExpect (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] (u v : V) (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    ℝ :=
  stateExpect (graphQaoaState p G k β γ) (graphEdgeTerm k u v)

/-- `graphEdgeExpect` is symmetric in `u` and `v`. -/
theorem graphEdgeExpect_comm (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) [NeZero k] (u v : V) (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    graphEdgeExpect p G k u v β γ = graphEdgeExpect p G k v u β γ := by
  classical
  unfold graphEdgeExpect graphEdgeTerm
  congr 2; ext x
  simp [ne_comm]

/-- `tensorPowV` is multiplicative. -/
theorem tensorPowV_mul (V : Type*) [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
    (A B : Matrix (ZMod k) (ZMod k) ℂ) :
    tensorPowV V A * tensorPowV V B = tensorPowV V (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, tensorPowV, Matrix.of_apply]
  rw [Fintype.prod_sum (fun (v : V) (c : ZMod k) ↦ A (x v) c * B c (y v))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm

/-- `tensorPowV V 1 = 1`. -/
theorem tensorPowV_one (V : Type*) [Fintype V] {k : ℕ} :
    tensorPowV V (1 : Matrix (ZMod k) (ZMod k) ℂ) = 1 := by
  classical
  ext x y
  simp only [tensorPowV, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- `(tensorPowV V A)ᴴ = tensorPowV V Aᴴ`. -/
theorem tensorPowV_conjTranspose (V : Type*) [Fintype V] {k : ℕ}
    (A : Matrix (ZMod k) (ZMod k) ℂ) :
    (tensorPowV V A)ᴴ = tensorPowV V Aᴴ := by
  ext x y; simp [tensorPowV, Matrix.conjTranspose_apply]

/-- `graphQaoaUnitary` is unitary. -/
theorem graphQaoaUnitary_mem_unitaryGroup (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    graphQaoaUnitary p G k β γ ∈ Matrix.unitaryGroup (V → ZMod k) ℂ := by
  induction p with
  | zero => exact one_mem _
  | succ p' ih =>
    unfold graphQaoaUnitary
    have hmix : tensorPowV V (mixerB k (β (Fin.last p'))) ∈
        Matrix.unitaryGroup (V → ZMod k) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorPowV_conjTranspose,
        tensorPowV_mul]
      have hU := Matrix.mem_unitaryGroup_iff.mp (mixerB_mem_unitaryGroup (β (Fin.last p')))
      rw [Matrix.star_eq_conjTranspose] at hU
      rw [hU, tensorPowV_one]
    have hph : graphPhaseSep G k (γ (Fin.last p')) ∈ Matrix.unitaryGroup (V → ZMod k) ℂ := by
      classical
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext x y
      simp only [graphPhaseSep, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def,
        ← Complex.exp_conj, ← Complex.exp_add]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        have h0 : -I * (γ (Fin.last p') : ℂ) * (kCutCost G k x : ℂ) +
            starRingEnd ℂ (-I * (γ (Fin.last p') : ℂ) * (kCutCost G k x : ℂ)) = 0 := by
          simp [mul_assoc]
        rw [h0, Complex.exp_zero]
      · simp [hxy]
    exact mul_mem (mul_mem hmix hph) (ih _ _)

/-- `plusPowVecV` has unit squared norm. -/
theorem dotProduct_star_plusPowVecV (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) [NeZero k] :
    star (plusPowVecV V k) ⬝ᵥ plusPowVecV V k = 1 := by
  simp only [dotProduct, Pi.star_apply, plusPowVecV]
  calc ∑ x : V → ZMod k,
          star (∏ v : V, plusVec k (x v)) * ∏ v : V, plusVec k (x v)
      = ∑ x : V → ZMod k, ∏ v : V, (star (plusVec k (x v)) * plusVec k (x v)) := by
        congr 1; ext x; rw [star_prod, Finset.prod_mul_distrib]
    _ = ∏ _v : V, ∑ c : ZMod k, star (plusVec k c) * plusVec k c :=
        (Fintype.prod_sum (fun (_ : V) (c : ZMod k) ↦ star (plusVec k c) * plusVec k c)).symm
    _ = 1 := Finset.prod_eq_one (fun _ _ ↦ dotProduct_star_plusVec (k := k))

/-- `graphQaoaState` has unit squared norm. -/
theorem dotProduct_star_graphQaoaState (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    star (graphQaoaState p G k β γ) ⬝ᵥ graphQaoaState p G k β γ = 1 := by
  unfold graphQaoaState
  have hU := Matrix.mem_unitaryGroup_iff'.mp (graphQaoaUnitary_mem_unitaryGroup p G k β γ)
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one, dotProduct_star_plusPowVecV]

/-- `0 ≤ graphEdgeExpect p G k u v β γ ≤ 1` (`main.tex:583`). -/
theorem graphEdgeExpect_bounds (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) [NeZero k] (u v : V) (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    0 ≤ graphEdgeExpect p G k u v β γ ∧ graphEdgeExpect p G k u v β γ ≤ 1 := by
  classical
  let ψ := graphQaoaState p G k β γ
  have hdiag : graphEdgeTerm k u v =
      Matrix.diagonal fun x : V → ZMod k ↦ ((if x u ≠ x v then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    ext x y
    simp only [graphEdgeTerm, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hexp : graphEdgeExpect p G k u v β γ =
      ∑ x : V → ZMod k, ‖ψ x‖ ^ 2 * (if x u ≠ x v then (1 : ℝ) else 0) := by
    unfold graphEdgeExpect
    rw [hdiag, stateExpect_diagonal_ofReal]
  have hnorm : ∑ x : V → ZMod k, ‖ψ x‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (dotProduct_star_graphQaoaState p G k β γ)
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    congr 1; ext x
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hexp]
  constructor
  · refine Finset.sum_nonneg fun x _ ↦ ?_
    split_ifs <;> positivity
  · rw [← hnorm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs <;> nlinarith [sq_nonneg ‖ψ x‖]

/-- Agreement between `graphQaoaUnitary` on `Fin n` and `qaoaUnitary`. -/
theorem graphQaoaUnitary_fin_eq (p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) [NeZero k]
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    graphQaoaUnitary p G k β γ =
      qaoaUnitary p n k (costEnergy (maxKCutCouplings G k)) β γ := by
  induction p with
  | zero => rw [qaoaUnitary_zero]; rfl
  | succ p' ih =>
    rw [qaoaUnitary_succ]
    unfold graphQaoaUnitary
    rw [ih]
    congr 1
    congr 1
    · ext x y
      simp only [tensorPowV, Matrix.of_apply, tensorPow_apply]
    · ext x y
      classical
      simp only [graphPhaseSep, phaseSep_eq_diagonal, Matrix.diagonal_apply,
        costEnergy_maxKCutCouplings, Complex.ofReal_natCast]

/-- Edge-sum decomposition of `qaoaEnergy` (`main.tex:577`):
`⟨ψ(θ) | C(G) | ψ(θ)⟩ = ∑_{e ∈ E(G)} ⟨ψ(θ) | C_e | ψ(θ)⟩`. -/
theorem qaoaEnergy_eq_sum_edgeFinset (p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) [NeZero k] (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    qaoaEnergy p G k β γ =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ graphEdgeExpect p G k u v β γ,
          fun u v ↦ graphEdgeExpect_comm p G k u v β γ⟩ e := by
  classical
  let ψ := graphQaoaState p G k β γ
  have hstate : qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ = ψ := by
    rw [qaoaState_eq_mulVec]
    unfold ψ graphQaoaState
    rw [← graphQaoaUnitary_fin_eq]
    congr 1
    ext x
    simp only [plusPowVec_apply, plusPowVecV]
  rw [qaoaEnergy_eq_stateExpect, hstate, maxKCutHamiltonian_eq_costHamiltonian,
    costHamiltonian_eq_diagonal, stateExpect_diagonal_ofReal]
  simp_rw [costEnergy_maxKCutCouplings, kCutCost_cast_real, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk]
    unfold graphEdgeExpect
    have hdiag : graphEdgeTerm k u v =
        Matrix.diagonal fun x : Fin n → ZMod k ↦ ((if x u ≠ x v then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      ext x y
      simp only [graphEdgeTerm, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hdiag, stateExpect_diagonal_ofReal]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp_all [ψ]

/-- Graph-isomorphism equivariance of `graphEdgeExpect`. -/
theorem graphEdgeExpect_congr (p : ℕ) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (k : ℕ) [NeZero k] (u v : V) (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    graphEdgeExpect p G k u v β γ = graphEdgeExpect p H k (φ u) (φ v) β γ := by
  classical
  let eConf : (W → ZMod k) ≃ (V → ZMod k) :=
    { toFun := fun x ↦ x ∘ φ
      invFun := fun y ↦ y ∘ φ.symm
      left_inv := fun x ↦ by ext w; simp
      right_inv := fun y ↦ by ext a; simp }
  have hcost : ∀ x : W → ZMod k, kCutCost G k (x ∘ φ) = kCutCost H k x := by
    intro x
    have h2G := two_mul_kCutCost G k (x ∘ φ)
    have h2H := two_mul_kCutCost H k x
    have hsum : (∑ a : V, ∑ b : V, if G.Adj a b ∧ x (φ a) ≠ x (φ b) then 1 else 0) =
        ∑ a : W, ∑ b : W, if H.Adj a b ∧ x a ≠ x b then 1 else 0 := by
      refine Fintype.sum_equiv φ.toEquiv _ _ fun a ↦ ?_
      refine Fintype.sum_equiv φ.toEquiv _ _ fun b ↦ ?_
      simp [φ.map_rel_iff]
    have h2eq : 2 * kCutCost G k (x ∘ φ) = 2 * kCutCost H k x := by
      rw [h2G, h2H]; exact hsum
    omega
  have hU : ∀ (q : ℕ) (β' : Fin q → ZMod k → ℝ) (γ' : Fin q → ℝ) (x y : W → ZMod k),
      graphQaoaUnitary q G k β' γ' (x ∘ φ) (y ∘ φ) = graphQaoaUnitary q H k β' γ' x y := by
    intro q
    induction q with
    | zero =>
      intro _ _ x y
      simp only [graphQaoaUnitary, Matrix.one_apply]
      have hiff : (x ∘ φ = y ∘ φ) ↔ (x = y) := eConf.injective.eq_iff
      simp [hiff]
    | succ q' ih =>
      intro β' γ' x y
      simp only [graphQaoaUnitary]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      symm
      refine Fintype.sum_equiv (M := ℂ) eConf _ _ fun z ↦ ?_
      dsimp only [eConf, Equiv.coe_fn_mk]
      rw [ih]
      congr 1
      simp only [graphPhaseSep, Matrix.mul_diagonal, tensorPowV, Matrix.of_apply, hcost]
      congr 1
      exact (Fintype.prod_equiv φ.toEquiv _ _ fun a ↦ rfl).symm
  have hstate : ∀ x : W → ZMod k,
      graphQaoaState p G k β γ (x ∘ φ) = graphQaoaState p H k β γ x := by
    intro x
    unfold graphQaoaState
    simp only [Matrix.mulVec, dotProduct]
    symm
    refine Fintype.sum_equiv (M := ℂ) eConf _ _ fun y ↦ ?_
    dsimp only [eConf, Equiv.coe_fn_mk]
    rw [hU]
    congr 1
    exact (Fintype.prod_equiv φ.toEquiv _ _ fun a ↦ rfl).symm
  have hdiagG : graphEdgeTerm k u v =
      Matrix.diagonal fun y : V → ZMod k ↦ ((if y u ≠ y v then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    ext x y; simp only [graphEdgeTerm, Matrix.diagonal_apply]; split_ifs <;> simp
  have hdiagH : graphEdgeTerm k (φ u) (φ v) =
      Matrix.diagonal fun x : W → ZMod k ↦
        ((if x (φ u) ≠ x (φ v) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    ext x y; simp only [graphEdgeTerm, Matrix.diagonal_apply]; split_ifs <;> simp
  unfold graphEdgeExpect
  rw [hdiagG, hdiagH, stateExpect_diagonal_ofReal, stateExpect_diagonal_ofReal]
  symm
  refine Fintype.sum_equiv (M := ℝ) eConf _ _ fun x ↦ ?_
  dsimp only [eConf, Equiv.coe_fn_mk]
  rw [hstate]
  simp

/-! ### Level-$p$ Heisenberg Light-Cone Locality (`main.tex:580`) -/

/-- Lift an operator on a subset `A : Finset V` to the full vertex space `V → ZMod k`
(acting as the identity outside `A`). -/
noncomputable def liftSubOp {V : Type*} (A : Finset V) {k : ℕ}
    (M : Matrix (A → ZMod k) (A → ZMod k) ℂ) : Matrix (V → ZMod k) (V → ZMod k) ℂ :=
  Matrix.of fun x y ↦ by
    classical
    exact if ∀ w : V, w ∉ A → x w = y w
      then M (fun a ↦ x a.1) (fun a ↦ y a.1)
      else 0

/-- Canonical splitting `(V → ZMod k) ≃ (A → ZMod k) × ({w : V // w ∉ A} → ZMod k)`. -/
private noncomputable def splitFinsetEquiv {V : Type*} (A : Finset V) (k : ℕ) :
    (V → ZMod k) ≃ (A → ZMod k) × ({w : V // w ∉ A} → ZMod k) where
  toFun x := (fun a ↦ x a.1, fun b ↦ x b.1)
  invFun p w := by classical exact if hw : w ∈ A then p.1 ⟨w, hw⟩ else p.2 ⟨w, hw⟩
  left_inv x := by
    classical
    ext w; dsimp only; split_ifs <;> rfl
  right_inv p := by
    classical
    rcases p with ⟨a, b⟩
    ext w <;> simp [w.2]

/-- Single-layer Heisenberg conjugation of a local operator `liftSubOp A M`:
if every `G`-edge incident to `A` has both endpoints in `B` (`A ⊆ B`), then conjugating
`liftSubOp A M` by one QAOA layer `(B(β)^{\otimes V} * e^{-i γ C(G)})` stays supported on `B`
and equals the lifted conjugation on the induced subgraph `G[B]`. -/
theorem heisenberg_one_layer_locality {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] (β : ZMod k → ℝ) (γ : ℝ)
    (A B : Finset V) (hAB : A ⊆ B)
    (hclosed : ∀ a ∈ A, ∀ w : V, G.Adj a w → w ∈ B)
    (M : Matrix (A → ZMod k) (A → ZMod k) ℂ) :
    let L := tensorPowV V (mixerB k β) * graphPhaseSep G k γ
    let LB := tensorPowV B (mixerB k β) * graphPhaseSep (G.induce (B : Set V)) k γ
    let M_B : Matrix (B → ZMod k) (B → ZMod k) ℂ :=
      Matrix.of fun x y ↦
        if ∀ b : B, b.1 ∉ A → x b = y b
        then M (fun a ↦ x ⟨a.1, hAB a.2⟩) (fun a ↦ y ⟨a.1, hAB a.2⟩)
        else 0
    Lᴴ * liftSubOp A M * L = liftSubOp B (LBᴴ * M_B * LB) := by
  classical
  intro L LB M_B
  let A' : Finset B := Finset.univ.filter fun b : B ↦ b.1 ∈ A
  -- Step 1: Mixer conjugation cancels outside `A`
  have hmix_cancel : ∀ {W : Type u} [Fintype W] [DecidableEq W] (S : Finset W)
      (N : Matrix (S → ZMod k) (S → ZMod k) ℂ),
      (tensorPowV W (mixerB k β))ᴴ * liftSubOp S N * tensorPowV W (mixerB k β) =
        liftSubOp S ((tensorPowV S (mixerB k β))ᴴ * N * tensorPowV S (mixerB k β)) := by
    intro W _ _ S N
    have hB_left : (mixerB k β)ᴴ * mixerB k β = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp (mixerB_mem_unitaryGroup β)
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [tensorPowV_conjTranspose, tensorPowV_conjTranspose]
    ext x y
    simp only [Matrix.mul_apply, tensorPowV, Matrix.of_apply, liftSubOp,
      Matrix.conjTranspose_apply]
    let e := splitFinsetEquiv S k
    have hprod_split : ∀ (f : W → ℂ),
        ∏ w : W, f w = (∏ a : S, f a.1) * ∏ b : {w : W // w ∉ S}, f b.1 := by
      intro f
      rw [(Finset.prod_mul_prod_compl S f).symm]
      congr 1
      · exact (Finset.prod_attach S f).symm
      · refine Finset.prod_bij (fun w hw ↦ ⟨w, Finset.mem_compl.mp hw⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun b _ ↦ ⟨b.1, Finset.mem_compl.mpr b.2, rfl⟩) (fun _ _ ↦ rfl)
    have hinner : ∀ b : W → ZMod k,
        (∑ a : W → ZMod k,
          (∏ w : W, star (mixerB k β (a w) (x w))) *
            (if ∀ w, w ∉ S → a w = b w
              then N (fun s ↦ a s.1) (fun s ↦ b s.1) else 0)) =
        (∏ w : {w : W // w ∉ S}, star (mixerB k β (b w.1) (x w.1))) *
          ∑ aS : S → ZMod k,
            (∏ s : S, star (mixerB k β (aS s) (x s.1))) * N aS (fun s ↦ b s.1) := by
      intro b
      rw [Fintype.sum_equiv e _
        (fun p ↦
          (∏ w : W, star (mixerB k β (e.symm p w) (x w))) *
            (if ∀ w, w ∉ S → e.symm p w = b w then N p.1 (fun s ↦ b s.1) else 0))
        (fun a ↦ by simp [e, splitFinsetEquiv])]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single (fun w : {w : W // w ∉ S} ↦ b w.1)]
      · rw [Finset.mul_sum]
        congr 1; ext aS
        have hcond : ∀ w : W, w ∉ S → e.symm (aS, fun w' ↦ b w'.1) w = b w :=
          fun w hw ↦ by simp [e, splitFinsetEquiv, hw]
        have hite : (if ∀ w : W, w ∉ S → e.symm (aS, fun w' ↦ b w'.1) w = b w
            then N aS (fun s ↦ b s.1) else 0) = N aS (fun s ↦ b s.1) :=
          ite_eq_left_of_eq_true _ _ (eq_true hcond)
        have h1' : (∏ s : S, star (mixerB k β (e.symm (aS, fun w' ↦ b w'.1) s.1) (x s.1))) =
            ∏ s : S, star (mixerB k β (aS s) (x s.1)) :=
          Finset.prod_congr rfl fun s _ ↦ by simp [e, splitFinsetEquiv, s.2]
        have h2' : (∏ w : {w : W // w ∉ S},
              star (mixerB k β (e.symm (aS, fun w' ↦ b w'.1) w.1) (x w.1))) =
            ∏ w : {w : W // w ∉ S}, star (mixerB k β (b w.1) (x w.1)) :=
          Finset.prod_congr rfl fun w _ ↦ by simp [e, splitFinsetEquiv, w.2]
        calc (∏ w : W, star (mixerB k β (e.symm (aS, fun w' ↦ b w'.1) w) (x w))) *
                (if ∀ w : W, w ∉ S → e.symm (aS, fun w' ↦ b w'.1) w = b w
                  then N aS (fun s ↦ b s.1) else 0)
            = (∏ w : W, star (mixerB k β (e.symm (aS, fun w' ↦ b w'.1) w) (x w))) *
                N aS (fun s ↦ b s.1) := congrArg (_ * ·) hite
          _ = ((∏ s : S, star (mixerB k β (aS s) (x s.1))) *
                ∏ w : {w : W // w ∉ S}, star (mixerB k β (b w.1) (x w.1))) *
                N aS (fun s ↦ b s.1) := by rw [hprod_split, h1', h2']
          _ = _ := by ring
      · intro z _ hz
        refine Finset.sum_eq_zero fun aS _ ↦ ?_
        have hnot : ¬ ∀ w : W, w ∉ S → e.symm (aS, z) w = b w := fun hall ↦ hz <| by
          ext ⟨w, hw⟩; simpa [e, splitFinsetEquiv, hw] using hall w hw
        exact (congrArg (_ * ·) (ite_eq_right_of_eq_false _ _ (eq_false hnot))).trans (mul_zero _)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep_b :
        (∑ b : W → ZMod k,
          (∑ a : W → ZMod k,
            (∏ w : W, star (mixerB k β (a w) (x w))) *
              (if ∀ w, w ∉ S → a w = b w
                then N (fun s ↦ a s.1) (fun s ↦ b s.1) else 0)) *
          ∏ w : W, mixerB k β (b w) (y w)) =
        ∑ b : W → ZMod k,
          ((∏ w : {w : W // w ∉ S}, star (mixerB k β (b w.1) (x w.1))) *
            ∑ aS : S → ZMod k,
              (∏ s : S, star (mixerB k β (aS s) (x s.1))) * N aS (fun s ↦ b s.1)) *
          ∏ w : W, mixerB k β (b w) (y w) :=
      Finset.sum_congr rfl fun b _ ↦ congrArg (· * _) (hinner b)
    refine (Finset.sum_congr rfl fun b _ ↦ congrArg (· * _)
      (Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·)
        (ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)))).trans (hstep_b.trans ?_)
    rw [Fintype.sum_equiv e _
      (fun p ↦
        ((∏ w : {w : W // w ∉ S}, star (mixerB k β (p.2 w) (x w.1))) *
          ∑ aS : S → ZMod k, (∏ s : S, star (mixerB k β (aS s) (x s.1))) * N aS p.1) *
        ((∏ s : S, mixerB k β (p.1 s) (y s.1)) *
          ∏ w : {w : W // w ∉ S}, mixerB k β (p.2 w) (y w.1)))
      (fun b ↦ by
        dsimp only [e, splitFinsetEquiv, Equiv.coe_fn_mk]
        rw [hprod_split (fun w ↦ mixerB k β (b w) (y w))])]
    rw [Fintype.sum_prod_type]
    have hfact :
        (∑ bS : S → ZMod k, ∑ z : {w : W // w ∉ S} → ZMod k,
          ((∏ w : {w : W // w ∉ S}, star (mixerB k β (z w) (x w.1))) *
            ∑ aS : S → ZMod k, (∏ s : S, star (mixerB k β (aS s) (x s.1))) * N aS bS) *
          ((∏ s : S, mixerB k β (bS s) (y s.1)) *
            ∏ w : {w : W // w ∉ S}, mixerB k β (z w) (y w.1))) =
        (∑ z : {w : W // w ∉ S} → ZMod k,
          ∏ w : {w : W // w ∉ S}, star (mixerB k β (z w) (x w.1)) * mixerB k β (z w) (y w.1)) *
        (∑ bS : S → ZMod k,
          (∑ aS : S → ZMod k, (∏ s : S, star (mixerB k β (aS s) (x s.1))) * N aS bS) *
          ∏ s : S, mixerB k β (bS s) (y s.1)) := by
      rw [Finset.mul_sum]; congr 1; ext bS; rw [Finset.sum_mul]; congr 1; ext z
      calc ((∏ w : {w : W // w ∉ S}, star (mixerB k β (z w) (x w.1))) *
              ∑ aS : S → ZMod k, (∏ s : S, star (mixerB k β (aS s) (x s.1))) * N aS bS) *
            ((∏ s : S, mixerB k β (bS s) (y s.1)) *
              ∏ w : {w : W // w ∉ S}, mixerB k β (z w) (y w.1))
          = ((∏ w : {w : W // w ∉ S}, star (mixerB k β (z w) (x w.1))) *
              ∏ w : {w : W // w ∉ S}, mixerB k β (z w) (y w.1)) *
            ((∑ aS : S → ZMod k, (∏ s : S, star (mixerB k β (aS s) (x s.1))) * N aS bS) *
              ∏ s : S, mixerB k β (bS s) (y s.1)) := by ring
        _ = _ := congrArg (· * _) Finset.prod_mul_distrib.symm
    rw [hfact]
    have hcompl :
        (∑ z : {w : W // w ∉ S} → ZMod k,
          ∏ w : {w : W // w ∉ S}, star (mixerB k β (z w) (x w.1)) * mixerB k β (z w) (y w.1)) =
        if ∀ w : W, w ∉ S → x w = y w then 1 else 0 := by
      refine (Fintype.prod_sum
        (fun (w : {w : W // w ∉ S}) (c : ZMod k) ↦
          star (mixerB k β c (x w.1)) * mixerB k β c (y w.1))).symm.trans ?_
      have h1 : ∀ w : {w : W // w ∉ S},
          (∑ c : ZMod k, star (mixerB k β c (x w.1)) * mixerB k β c (y w.1)) =
            if x w.1 = y w.1 then 1 else 0 := by
        intro w
        have he := congrArg (fun M : Matrix (ZMod k) (ZMod k) ℂ ↦ M (x w.1) (y w.1)) hB_left
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
      refine (Finset.prod_congr rfl fun w _ ↦ h1 w).trans ?_
      by_cases hall : ∀ w : W, w ∉ S → x w = y w
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        exact Finset.prod_eq_one fun w _ ↦ by simp [hall w.1 w.2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
        push Not at hall
        obtain ⟨w, hw, hne⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨w, hw⟩ : {w : W // w ∉ S})) (by simp [hne])
    rw [hcompl]
    split_ifs <;> simp
  -- Step 2: Notice `M_B = liftSubOp A' M_A'` where `A' ⊆ B` corresponds to `A`.
  let eA : A' ≃ A :=
    { toFun := fun a ↦ ⟨a.1.1, (Finset.mem_filter.mp a.2).2⟩
      invFun := fun a ↦ ⟨⟨a.1, hAB a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let N_A' : Matrix (A' → ZMod k) (A' → ZMod k) ℂ :=
    Matrix.of fun u v ↦ M (fun a ↦ u (eA.symm a)) (fun a ↦ v (eA.symm a))
  have hMB_eq : M_B = liftSubOp A' N_A' := by
    ext x y
    dsimp only [M_B, liftSubOp, N_A', Matrix.of_apply]
    have hiff : (∀ b : B, b.1 ∉ A → x b = y b) ↔ (∀ b : B, b ∉ A' → x b = y b) := by
      simp [A']
    by_cases h1 : ∀ b : B, b.1 ∉ A → x b = y b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h1))]
      congr 1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h1))]
  -- Step 3: Phase-difference invariance outside `A`
  have hcost_diff : ∀ x y : V → ZMod k, (∀ w : V, w ∉ A → x w = y w) →
      (kCutCost G k x : ℂ) - (kCutCost G k y : ℂ) =
        (kCutCost (G.induce (B : Set V)) k (fun b ↦ x b.1) : ℂ) -
        (kCutCost (G.induce (B : Set V)) k (fun b ↦ y b.1) : ℂ) := by
    intro x y hxy
    have h2 : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (z₁ z₂ : W → ZMod k),
        2 * ((kCutCost H k z₁ : ℤ) - (kCutCost H k z₂ : ℤ)) =
          ∑ u : W, ∑ v : W,
            ((if H.Adj u v ∧ z₁ u ≠ z₁ v then (1 : ℤ) else 0) -
             (if H.Adj u v ∧ z₂ u ≠ z₂ v then (1 : ℤ) else 0)) := by
      intro W _ H z₁ z₂
      have h1Z : (2 : ℤ) * (kCutCost H k z₁ : ℤ) =
          ∑ u : W, ∑ v : W, if H.Adj u v ∧ z₁ u ≠ z₁ v then (1 : ℤ) else 0 := by
        simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℤ)) (two_mul_kCutCost H k z₁)
      have h2Z : (2 : ℤ) * (kCutCost H k z₂ : ℤ) =
          ∑ u : W, ∑ v : W, if H.Adj u v ∧ z₂ u ≠ z₂ v then (1 : ℤ) else 0 := by
        simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℤ)) (two_mul_kCutCost H k z₂)
      simp_rw [Finset.sum_sub_distrib]; linarith
    have hZ : (kCutCost G k x : ℤ) - (kCutCost G k y : ℤ) =
        (kCutCost (G.induce (B : Set V)) k (fun b ↦ x b.1) : ℤ) -
        (kCutCost (G.induce (B : Set V)) k (fun b ↦ y b.1) : ℤ) := by
      have hG := h2 V G x y
      have hB := h2 (B : Set V) (G.induce (B : Set V)) (fun b ↦ x b.1) (fun b ↦ y b.1)
      have hsum_eq :
          (∑ u : V, ∑ v : V,
            ((if G.Adj u v ∧ x u ≠ x v then (1 : ℤ) else 0) -
             (if G.Adj u v ∧ y u ≠ y v then (1 : ℤ) else 0))) =
          ∑ u : (B : Set V), ∑ v : (B : Set V),
            ((if (G.induce (B : Set V)).Adj u v ∧ x u.1 ≠ x v.1 then (1 : ℤ) else 0) -
             (if (G.induce (B : Set V)).Adj u v ∧ y u.1 ≠ y v.1 then (1 : ℤ) else 0)) := by
        have hzero_out : ∀ u v : V, (u ∉ B ∨ v ∉ B) →
            (if G.Adj u v ∧ x u ≠ x v then (1 : ℤ) else 0) -
            (if G.Adj u v ∧ y u ≠ y v then (1 : ℤ) else 0) = 0 := by
          intro u v hout
          by_cases hadj : G.Adj u v
          · have huA : u ∉ A := fun huA ↦
              hout.elim (fun h ↦ h (hAB huA)) (fun h ↦ h (hclosed u huA v hadj))
            have hvA : v ∉ A := fun hvA ↦
              hout.elim (fun h ↦ h (hclosed v hvA u hadj.symm)) (fun h ↦ h (hAB hvA))
            rw [hxy u huA, hxy v hvA, sub_self]
          · simp [hadj]
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · rw [← Finset.sum_attach B]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ B), ← Finset.sum_attach B]
          · rfl
          · intro v _ hvB; exact hzero_out u.1 v (Or.inr hvB)
        · intro u _ huB; exact Finset.sum_eq_zero fun v _ ↦ hzero_out u v (Or.inl huB)
      have h2eq : 2 * ((kCutCost G k x : ℤ) - (kCutCost G k y : ℤ)) =
          2 * ((kCutCost (G.induce (B : Set V)) k (fun b ↦ x b.1) : ℤ) -
            (kCutCost (G.induce (B : Set V)) k (fun b ↦ y b.1) : ℤ)) :=
        hG.trans (hsum_eq.trans hB.symm)
      omega
    simpa using congrArg (Int.cast (R := ℂ)) hZ
  -- Step 4: Combine mixer conjugation and phase-separator conjugation
  dsimp only [L, LB]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have h1 :
      (graphPhaseSep G k γ)ᴴ * (tensorPowV V (mixerB k β))ᴴ * liftSubOp A M *
        (tensorPowV V (mixerB k β) * graphPhaseSep G k γ) =
      (graphPhaseSep G k γ)ᴴ *
        ((tensorPowV V (mixerB k β))ᴴ * liftSubOp A M * tensorPowV V (mixerB k β)) *
        graphPhaseSep G k γ := by simp only [Matrix.mul_assoc]
  have h2 :
      (graphPhaseSep (G.induce (B : Set V)) k γ)ᴴ * (tensorPowV B (mixerB k β))ᴴ * M_B *
        (tensorPowV B (mixerB k β) * graphPhaseSep (G.induce (B : Set V)) k γ) =
      (graphPhaseSep (G.induce (B : Set V)) k γ)ᴴ *
        ((tensorPowV B (mixerB k β))ᴴ * liftSubOp A' N_A' * tensorPowV B (mixerB k β)) *
        graphPhaseSep (G.induce (B : Set V)) k γ := by rw [hMB_eq]; simp only [Matrix.mul_assoc]
  rw [h1, hmix_cancel, h2, hmix_cancel]
  ext x y
  simp only [graphPhaseSep, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, liftSubOp, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
    ← Complex.exp_conj]
  by_cases hA : ∀ w : V, w ∉ A → x w = y w
  · have hB : ∀ w : V, w ∉ B → x w = y w := fun w hwB ↦ hA w (fun hwA ↦ hwB (hAB hwA))
    have hA' : ∀ b : B, b ∉ A' → x b.1 = y b.1 := fun b hb ↦ hA b.1 (by simpa [A'] using hb)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB),
      ite_eq_left_of_eq_true _ _ (eq_true hA')]
    have hmid :
        ((tensorPowV A (mixerB k β))ᴴ * M * tensorPowV A (mixerB k β))
          (fun a ↦ x a.1) (fun a ↦ y a.1) =
        ((tensorPowV A' (mixerB k β))ᴴ * N_A' * tensorPowV A' (mixerB k β))
          (fun a ↦ x a.1.1) (fun a ↦ y a.1.1) := by
      let eConf : (A' → ZMod k) ≃ (A → ZMod k) :=
        { toFun := fun f a ↦ f (eA.symm a), invFun := fun g a ↦ g (eA a),
          left_inv := fun f ↦ by ext a; simp, right_inv := fun g ↦ by ext a; simp }
      simp only [Matrix.mul_apply, tensorPowV, Matrix.of_apply,
        Matrix.conjTranspose_apply, N_A']
      refine (Fintype.sum_equiv eConf _ _ fun u ↦ ?_).symm
      congr 1
      · refine Fintype.sum_equiv eConf _ _ fun v ↦ ?_
        congr 1
        exact congrArg star (Fintype.prod_equiv eA _ _ fun a ↦ by simp [eConf, eA])
      · exact Fintype.prod_equiv eA _ _ fun a ↦ by simp [eConf, eA]
    rw [hmid]
    have hexp_eq :
        Complex.exp ((starRingEnd ℂ) (-I * (γ : ℂ) * (kCutCost G k x : ℂ))) *
          Complex.exp (-I * (γ : ℂ) * (kCutCost G k y : ℂ)) =
        Complex.exp ((starRingEnd ℂ) (-I * (γ : ℂ) *
            (kCutCost (G.induce (B : Set V)) k (fun b ↦ x b.1) : ℂ))) *
          Complex.exp (-I * (γ : ℂ) *
            (kCutCost (G.induce (B : Set V)) k (fun b ↦ y b.1) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_natCast]
      linear_combination I * (γ : ℂ) * hcost_diff x y hA
    calc Complex.exp ((starRingEnd ℂ) (-I * (γ : ℂ) * (kCutCost G k x : ℂ))) *
            (((tensorPowV A' (mixerB k β))ᴴ * N_A' * tensorPowV A' (mixerB k β))
              (fun a ↦ x a.1.1) (fun a ↦ y a.1.1)) *
            Complex.exp (-I * (γ : ℂ) * (kCutCost G k y : ℂ))
        = (Complex.exp ((starRingEnd ℂ) (-I * (γ : ℂ) * (kCutCost G k x : ℂ))) *
            Complex.exp (-I * (γ : ℂ) * (kCutCost G k y : ℂ))) *
            (((tensorPowV A' (mixerB k β))ᴴ * N_A' * tensorPowV A' (mixerB k β))
              (fun a ↦ x a.1.1) (fun a ↦ y a.1.1)) := by ring
      _ = (Complex.exp ((starRingEnd ℂ) (-I * (γ : ℂ) *
              (kCutCost (G.induce (B : Set V)) k (fun b ↦ x b.1) : ℂ))) *
            Complex.exp (-I * (γ : ℂ) *
              (kCutCost (G.induce (B : Set V)) k (fun b ↦ y b.1) : ℂ))) *
            (((tensorPowV A' (mixerB k β))ᴴ * N_A' * tensorPowV A' (mixerB k β))
              (fun a ↦ x a.1.1) (fun a ↦ y a.1.1)) := by rw [hexp_eq]
      _ = Complex.exp ((starRingEnd ℂ) (-I * (γ : ℂ) *
              (kCutCost (G.induce (B : Set V)) k (fun b ↦ x b.1) : ℂ))) *
            (((tensorPowV A' (mixerB k β))ᴴ * N_A' * tensorPowV A' (mixerB k β))
              (fun a ↦ x a.1.1) (fun a ↦ y a.1.1)) *
            Complex.exp (-I * (γ : ℂ) *
              (kCutCost (G.induce (B : Set V)) k (fun b ↦ y b.1) : ℂ)) := by ring
      _ = _ := by congr!
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hA), mul_zero, zero_mul]
    by_cases hB : ∀ w : V, w ∉ B → x w = y w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
      have hnotA' : ¬ ∀ b : B, b ∉ A' → x b.1 = y b.1 := fun h1 ↦ hA fun w hwA ↦
        if hwB : w ∈ B then h1 ⟨w, hwB⟩ (by simpa [A'] using hwA) else hB w hwB
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnotA'), mul_zero, zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB)]

/-- The $r$-ball around a finite vertex subset `S : Finset V` in `G` (using `G.edist`). -/
noncomputable def ballFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun w : V ↦ ∃ s ∈ S, G.edist w s ≤ (r : ℕ∞)

/-- `ballFinset G 0 S = S`. -/
theorem ballFinset_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ballFinset G 0 S = S := by
  classical
  ext w
  simp only [ballFinset, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
    nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  exact ⟨by rintro ⟨s, hs, rfl⟩; exact hs, fun hw ↦ ⟨w, hw, rfl⟩⟩

/-- `ballFinset G r S ⊆ ballFinset G (r + 1) S`. -/
theorem ballFinset_subset_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (S : Finset V) :
    ballFinset G r S ⊆ ballFinset G (r + 1) S := by
  classical
  intro w hw
  simp only [ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨s, hs, hd⟩ := hw
  exact ⟨s, hs, hd.trans (by exact_mod_cast Nat.le_succ r)⟩

/-- Every neighbor of a vertex in `ballFinset G r S` belongs to `ballFinset G (r + 1) S`. -/
theorem adj_mem_ballFinset_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (S : Finset V) {a w : V} (ha : a ∈ ballFinset G r S) (hadj : G.Adj a w) :
    w ∈ ballFinset G (r + 1) S := by
  classical
  simp only [ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨s, hs, hd⟩ := ha
  refine ⟨s, hs, ?_⟩
  have h1 : G.edist w a = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm
  calc G.edist w s ≤ G.edist w a + G.edist a s := SimpleGraph.edist_triangle
    _ = 1 + G.edist a s := by rw [h1]
    _ ≤ 1 + (r : ℕ∞) := add_le_add_right hd 1
    _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Expectation of a lifted operator `liftSubOp B X` in `|+^V⟩` equals its expectation in
`|+^B⟩`. -/
private theorem plusPowVecV_expect_liftSubOp {V : Type u} [Fintype V] [DecidableEq V]
    (B : Finset V) (k : ℕ) [NeZero k] (X : Matrix (B → ZMod k) (B → ZMod k) ℂ) :
    star (plusPowVecV V k) ⬝ᵥ (liftSubOp B X *ᵥ plusPowVecV V k) =
      star (plusPowVecV B k) ⬝ᵥ (X *ᵥ plusPowVecV B k) := by
  classical
  let e := splitFinsetEquiv B k
  have hplus_split : ∀ x : V → ZMod k,
      plusPowVecV V k x =
        plusPowVecV B k (fun b ↦ x b.1) *
          ∏ w : {w : V // w ∉ B}, plusVec k (x w.1) := by
    intro x
    unfold plusPowVecV
    rw [(Finset.prod_mul_prod_compl B (fun w ↦ plusVec k (x w))).symm]
    congr 1
    · exact (Finset.prod_attach B _).symm
    · refine Finset.prod_bij (fun w hw ↦ ⟨w, Finset.mem_compl.mp hw⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun b _ ↦ ⟨b.1, Finset.mem_compl.mpr b.2, rfl⟩) (fun _ _ ↦ rfl)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, liftSubOp, Matrix.of_apply]
  rw [Fintype.sum_equiv e _
    (fun px ↦
      star (plusPowVecV V k (e.symm px)) *
        ∑ py : (B → ZMod k) × ({w : V // w ∉ B} → ZMod k),
          (if ∀ w : V, w ∉ B → e.symm px w = e.symm py w then X px.1 py.1 else 0) *
            plusPowVecV V k (e.symm py))
    (fun x ↦ by
      congr 1
      · simp [e, splitFinsetEquiv]
      · refine Fintype.sum_equiv e _ _ fun y ↦ ?_
        simp [e, splitFinsetEquiv])]
  rw [Fintype.sum_prod_type]
  have hcollapse : ∀ (a : B → ZMod k) (z : {w : V // w ∉ B} → ZMod k),
      (∑ py : (B → ZMod k) × ({w : V // w ∉ B} → ZMod k),
        (if ∀ w : V, w ∉ B → e.symm (a, z) w = e.symm py w then X a py.1 else 0) *
          plusPowVecV V k (e.symm py)) =
      (∏ w : {w : V // w ∉ B}, plusVec k (z w)) *
        ∑ b : B → ZMod k, X a b * plusPowVecV B k b := by
    intro a z
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
    · rw [Finset.mul_sum]
      congr 1; ext b
      have hcond : ∀ w : V, w ∉ B → e.symm (a, z) w = e.symm (b, z) w := by
        intro w hw; simp [e, splitFinsetEquiv, hw]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hplus_split]
      have h1' : (fun s : B ↦ e.symm (b, z) s.1) = b := by ext s; simp [e, splitFinsetEquiv, s.2]
      have h2' : (∏ w : {w : V // w ∉ B}, plusVec k (e.symm (b, z) w.1)) =
          ∏ w : {w : V // w ∉ B}, plusVec k (z w) :=
        Finset.prod_congr rfl fun w _ ↦ by simp [e, splitFinsetEquiv, w.2]
      rw [h1', h2']; ring
    · intro z' _ hz'
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ ∀ w : V, w ∉ B → e.symm (a, z) w = e.symm (b, z') w := fun hall ↦ hz' <| by
        ext ⟨w, hw⟩; simpa [e, splitFinsetEquiv, hw] using (hall w hw).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  have hsplit_x : ∀ (a : B → ZMod k) (z : {w : V // w ∉ B} → ZMod k),
      star (plusPowVecV V k (e.symm (a, z))) =
        star (plusPowVecV B k a) * star (∏ w : {w : V // w ∉ B}, plusVec k (z w)) := by
    intro a z
    rw [hplus_split, star_mul']
    have h1 : (fun s : B ↦ e.symm (a, z) s.1) = a := by ext s; simp [e, splitFinsetEquiv, s.2]
    have h2 : (∏ w : {w : V // w ∉ B}, plusVec k (e.symm (a, z) w.1)) =
        ∏ w : {w : V // w ∉ B}, plusVec k (z w) :=
      Finset.prod_congr rfl fun w _ ↦ by simp [e, splitFinsetEquiv, w.2]
    rw [h1, h2]
  simp_rw [hsplit_x]
  have hnorm_rest :
      ∑ z : {w : V // w ∉ B} → ZMod k,
        star (∏ w : {w : V // w ∉ B}, plusVec k (z w)) *
          ∏ w : {w : V // w ∉ B}, plusVec k (z w) = 1 := by
    calc ∑ z : {w : V // w ∉ B} → ZMod k,
            star (∏ w : {w : V // w ∉ B}, plusVec k (z w)) *
              ∏ w : {w : V // w ∉ B}, plusVec k (z w)
        = ∑ z : {w : V // w ∉ B} → ZMod k,
            ∏ w : {w : V // w ∉ B}, star (plusVec k (z w)) * plusVec k (z w) := by
          congr 1; ext z; rw [star_prod, Finset.prod_mul_distrib]
      _ = ∏ _w : {w : V // w ∉ B}, ∑ c : ZMod k, star (plusVec k c) * plusVec k c :=
          (Fintype.prod_sum
            (fun (_ : {w : V // w ∉ B}) (c : ZMod k) ↦ star (plusVec k c) * plusVec k c)).symm
      _ = 1 := Finset.prod_eq_one (fun _ _ ↦ dotProduct_star_plusVec (k := k))
  calc ∑ a : B → ZMod k, ∑ z : {w : V // w ∉ B} → ZMod k,
          star (plusPowVecV B k a) * star (∏ w : {w : V // w ∉ B}, plusVec k (z w)) *
            ((∏ w : {w : V // w ∉ B}, plusVec k (z w)) *
              ∑ b : B → ZMod k, X a b * plusPowVecV B k b)
      = ∑ a : B → ZMod k,
          (∑ z : {w : V // w ∉ B} → ZMod k,
            star (∏ w : {w : V // w ∉ B}, plusVec k (z w)) *
              ∏ w : {w : V // w ∉ B}, plusVec k (z w)) *
          (star (plusPowVecV B k a) * ∑ b : B → ZMod k, X a b * plusPowVecV B k b) := by
        congr 1; ext a; rw [Finset.sum_mul]; congr 1; ext z; ring
    _ = ∑ a : B → ZMod k,
          star (plusPowVecV B k a) * ∑ b : B → ZMod k, X a b * plusPowVecV B k b := by
        simp_rw [hnorm_rest, one_mul]

/-- Level-$p$ Heisenberg light-cone locality (`main.tex:580`):
for any subset `S : Finset V` and observable `M` on `S`, the expectation
`⟨ψ_G(β, γ) | liftSubOp S M | ψ_G(β, γ)⟩` depends only on the induced subgraph on
`B = ballFinset G p S`. -/
theorem stateExpect_liftSubOp_locality (p : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ)
    (S : Finset V) (M : Matrix (S → ZMod k) (S → ZMod k) ℂ) :
    let B := ballFinset G p S
    let hSB : S ⊆ B := by
      have hmono : ∀ r : ℕ, S ⊆ ballFinset G r S := by
        intro r
        induction r with
        | zero => rw [ballFinset_zero]
        | succ r ih => exact ih.trans (ballFinset_subset_succ G r S)
      exact hmono p
    let MB : Matrix (B → ZMod k) (B → ZMod k) ℂ :=
      Matrix.of fun x y ↦
        if ∀ b : B, b.1 ∉ S → x b = y b
        then M (fun s ↦ x ⟨s.1, hSB s.2⟩) (fun s ↦ y ⟨s.1, hSB s.2⟩)
        else 0
    stateExpect (graphQaoaState p G k β γ) (liftSubOp S M) =
      stateExpect (graphQaoaState p (G.induce (B : Set V)) k β γ) MB := by
  classical
  have hOp : ∀ (q : ℕ) (S₀ B₀ : Finset V) (hS₀B₀ : S₀ ⊆ B₀)
      (hball : ballFinset G q S₀ ⊆ B₀)
      (β' : Fin q → ZMod k → ℝ) (γ' : Fin q → ℝ)
      (N : Matrix (S₀ → ZMod k) (S₀ → ZMod k) ℂ),
      let NB : Matrix (B₀ → ZMod k) (B₀ → ZMod k) ℂ :=
        Matrix.of fun x y ↦
          if ∀ b : B₀, b.1 ∉ S₀ → x b = y b
          then N (fun s ↦ x ⟨s.1, hS₀B₀ s.2⟩) (fun s ↦ y ⟨s.1, hS₀B₀ s.2⟩)
          else 0
      (graphQaoaUnitary q G k β' γ')ᴴ * liftSubOp S₀ N * graphQaoaUnitary q G k β' γ' =
        liftSubOp B₀ ((graphQaoaUnitary q (G.induce (B₀ : Set V)) k β' γ')ᴴ * NB *
          graphQaoaUnitary q (G.induce (B₀ : Set V)) k β' γ') := by
    intro q
    induction q with
    | zero =>
      intro S₀ B₀ hS₀B₀ _ _ _ N
      simp only [graphQaoaUnitary, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      ext x y
      dsimp only [liftSubOp, Matrix.of_apply]
      by_cases hS : ∀ w : V, w ∉ S₀ → x w = y w
      · have hB : ∀ w : V, w ∉ B₀ → x w = y w := fun w hw ↦ hS w fun hs ↦ hw (hS₀B₀ hs)
        have hBS : ∀ b : B₀, b.1 ∉ S₀ → x b.1 = y b.1 := fun b hb ↦ hS b.1 hb
        rw [ite_eq_left_of_eq_true _ _ (eq_true hS), ite_eq_left_of_eq_true _ _ (eq_true hB),
          ite_eq_left_of_eq_true _ _ (eq_true hBS)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)]
        by_cases hB : ∀ w : V, w ∉ B₀ → x w = y w
        · have hnotBS : ¬ ∀ b : B₀, b.1 ∉ S₀ → x b.1 = y b.1 := fun h1 ↦ hS fun w hwS ↦
            if hwB : w ∈ B₀ then h1 ⟨w, hwB⟩ hwS else hB w hwB
          rw [ite_eq_left_of_eq_true _ _ (eq_true hB),
            ite_eq_right_of_eq_false _ _ (eq_false hnotBS)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hB)]
    | succ q' ih =>
      intro S₀ B₀ hS₀B₀ hball β' γ' N
      let S₁ := ballFinset G 1 S₀
      have hS₀S₁ : S₀ ⊆ S₁ := by
        rw [← ballFinset_zero G S₀]
        exact ballFinset_subset_succ G 0 S₀
      have hclosed₁ : ∀ a ∈ S₀, ∀ w : V, G.Adj a w → w ∈ S₁ := by
        intro a ha w hadj
        have ha0 : a ∈ ballFinset G 0 S₀ := by rwa [ballFinset_zero]
        exact adj_mem_ballFinset_succ G 0 S₀ ha0 hadj
      have hball_nest : ballFinset G q' S₁ ⊆ ballFinset G (q' + 1) S₀ := by
        intro w hw
        simp only [ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        obtain ⟨u, hu, hwu⟩ := hw
        simp only [S₁, ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨s, hs, hus⟩ := hu
        refine ⟨s, hs, ?_⟩
        calc G.edist w s ≤ G.edist w u + G.edist u s := SimpleGraph.edist_triangle
          _ ≤ (q' : ℕ∞) + (1 : ℕ∞) := add_le_add hwu hus
          _ = ((q' + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      have hS₁B₀ : S₁ ⊆ B₀ := by
        have hmono : ∀ r : ℕ, S₁ ⊆ ballFinset G r S₁ := by
          intro r; induction r with
          | zero => rw [ballFinset_zero]
          | succ r ih' => exact ih'.trans (ballFinset_subset_succ G r S₁)
        exact (hmono q').trans (hball_nest.trans hball)
      let L_top := tensorPowV V (mixerB k (β' (Fin.last q'))) *
        graphPhaseSep G k (γ' (Fin.last q'))
      let L_top_S₁ := tensorPowV S₁ (mixerB k (β' (Fin.last q'))) *
        graphPhaseSep (G.induce (S₁ : Set V)) k (γ' (Fin.last q'))
      let L_top_B₀ := tensorPowV B₀ (mixerB k (β' (Fin.last q'))) *
        graphPhaseSep (G.induce (B₀ : Set V)) k (γ' (Fin.last q'))
      let N₁ : Matrix (S₁ → ZMod k) (S₁ → ZMod k) ℂ :=
        Matrix.of fun x y ↦
          if ∀ b : S₁, b.1 ∉ S₀ → x b = y b
          then N (fun s ↦ x ⟨s.1, hS₀S₁ s.2⟩) (fun s ↦ y ⟨s.1, hS₀S₁ s.2⟩)
          else 0
      let M₁ : Matrix (S₁ → ZMod k) (S₁ → ZMod k) ℂ := L_top_S₁ᴴ * N₁ * L_top_S₁
      have hstep1 : L_topᴴ * liftSubOp S₀ N * L_top = liftSubOp S₁ M₁ :=
        heisenberg_one_layer_locality G k (β' (Fin.last q')) (γ' (Fin.last q')) S₀ S₁ hS₀S₁
          hclosed₁ N
      have hstep2 := ih S₁ B₀ hS₁B₀ (hball_nest.trans hball)
        (fun t ↦ β' t.castSucc) (fun t ↦ γ' t.castSucc) M₁
      let S₀B : Finset B₀ := Finset.univ.filter fun b : B₀ ↦ b.1 ∈ S₀
      let S₁B : Finset B₀ := Finset.univ.filter fun b : B₀ ↦ b.1 ∈ S₁
      have hS₀BS₁B : S₀B ⊆ S₁B := by
        intro b hb; simp only [S₀B, S₁B, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hS₀S₁ hb
      have hclosed_B : ∀ a ∈ S₀B, ∀ w : B₀, (G.induce (B₀ : Set V)).Adj a w → w ∈ S₁B := by
        intro a ha w hadj
        simp only [S₀B, S₁B, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact hclosed₁ a.1 ha w.1 hadj
      let e₀ : S₀B ≃ S₀ :=
        { toFun := fun a ↦ ⟨a.1.1, (Finset.mem_filter.mp a.2).2⟩
          invFun := fun a ↦ ⟨⟨a.1, hS₀B₀ a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let e₁ : S₁B ≃ S₁ :=
        { toFun := fun a ↦ ⟨a.1.1, (Finset.mem_filter.mp a.2).2⟩
          invFun := fun a ↦ ⟨⟨a.1, hS₁B₀ a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let N₀B : Matrix (S₀B → ZMod k) (S₀B → ZMod k) ℂ :=
        Matrix.of fun u v ↦ N (fun s ↦ u (e₀.symm s)) (fun s ↦ v (e₀.symm s))
      have hNB_eq :
          (Matrix.of fun x y : B₀ → ZMod k ↦
            if ∀ b : B₀, b.1 ∉ S₀ → x b = y b
            then N (fun s ↦ x ⟨s.1, hS₀B₀ s.2⟩) (fun s ↦ y ⟨s.1, hS₀B₀ s.2⟩)
            else 0) = liftSubOp S₀B N₀B := by
        ext x y
        dsimp only [liftSubOp, N₀B, Matrix.of_apply]
        have hiff : (∀ b : B₀, b.1 ∉ S₀ → x b = y b) ↔ (∀ b : B₀, b ∉ S₀B → x b = y b) := by
          simp [S₀B]
        by_cases h1 : ∀ b : B₀, b.1 ∉ S₀ → x b = y b
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h1))]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h1))]
      have hinner_B := heisenberg_one_layer_locality (G.induce (B₀ : Set V)) k
        (β' (Fin.last q')) (γ' (Fin.last q')) S₀B S₁B hS₀BS₁B hclosed_B N₀B
      have hM₁B_eq :
          (Matrix.of fun x y : B₀ → ZMod k ↦
            if ∀ b : B₀, b.1 ∉ S₁ → x b = y b
            then M₁ (fun s ↦ x ⟨s.1, hS₁B₀ s.2⟩) (fun s ↦ y ⟨s.1, hS₁B₀ s.2⟩)
            else 0) =
          L_top_B₀ᴴ *
            (Matrix.of fun x y : B₀ → ZMod k ↦
              if ∀ b : B₀, b.1 ∉ S₀ → x b = y b
              then N (fun s ↦ x ⟨s.1, hS₀B₀ s.2⟩) (fun s ↦ y ⟨s.1, hS₀B₀ s.2⟩)
              else 0) * L_top_B₀ := by
        rw [hNB_eq]
        have hL_B : L_top_B₀ = tensorPowV (B₀ : Set V) (mixerB k (β' (Fin.last q'))) *
            graphPhaseSep (G.induce (B₀ : Set V)) k (γ' (Fin.last q')) := rfl
        rw [hL_B, hinner_B]
        have hcost₁ : ∀ u : S₁ → ZMod k,
            kCutCost ((G.induce (B₀ : Set V)).induce (S₁B : Set B₀)) k (u ∘ e₁) =
              kCutCost (G.induce (S₁ : Set V)) k u := by
          intro u
          have h2a := two_mul_kCutCost ((G.induce (B₀ : Set V)).induce (S₁B : Set B₀)) k (u ∘ e₁)
          have h2b := two_mul_kCutCost (G.induce (S₁ : Set V)) k u
          have hsum :
              (∑ a : S₁B, ∑ b : S₁B,
                if ((G.induce (B₀ : Set V)).induce (S₁B : Set B₀)).Adj a b ∧
                  u (e₁ a) ≠ u (e₁ b) then 1 else 0) =
              ∑ a : S₁, ∑ b : S₁,
                if (G.induce (S₁ : Set V)).Adj a b ∧ u a ≠ u b then 1 else 0 :=
            Fintype.sum_equiv e₁ _ _ fun _ ↦ Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl
          have h2eq : 2 * kCutCost ((G.induce (B₀ : Set V)).induce (S₁B : Set B₀)) k (u ∘ e₁) =
              2 * kCutCost (G.induce (S₁ : Set V)) k u := by rw [h2a, h2b]; exact hsum
          omega
        let eConf₁ : (S₁ → ZMod k) ≃ (S₁B → ZMod k) :=
          { toFun := fun u a ↦ u (e₁ a), invFun := fun v a ↦ v (e₁.symm a),
            left_inv := fun u ↦ by ext a; simp, right_inv := fun v ↦ by ext a; simp }
        ext x y
        dsimp only [liftSubOp, Matrix.of_apply]
        have hiff : (∀ b : B₀, b.1 ∉ S₁ → x b = y b) ↔ (∀ b : B₀, b ∉ S₁B → x b = y b) := by
          simp [S₁B]
        by_cases h1 : ∀ b : B₀, b.1 ∉ S₁ → x b = y b
        · refine (ite_eq_left_of_eq_true _ _ (eq_true h1)).trans
            (Eq.trans ?_ (ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h1))).symm)
          let LB_S₁B := tensorPowV S₁B (mixerB k (β' (Fin.last q'))) *
            graphPhaseSep ((G.induce (B₀ : Set V)).induce (S₁B : Set B₀)) k (γ' (Fin.last q'))
          have hL_eq : ∀ u v : S₁ → ZMod k, L_top_S₁ u v = LB_S₁B (eConf₁ u) (eConf₁ v) := by
            intro u v
            simp only [L_top_S₁, LB_S₁B, graphPhaseSep, Matrix.mul_diagonal, tensorPowV,
              Matrix.of_apply]
            rw [show kCutCost ((G.induce (B₀ : Set V)).induce (S₁B : Set B₀)) k (eConf₁ v) =
                kCutCost (G.induce (S₁ : Set V)) k v from hcost₁ v]
            congr 1; exact (Fintype.prod_equiv e₁ _ _ fun a ↦ by simp [eConf₁]).symm
          have hN₁_eq : ∀ u v : S₁ → ZMod k,
              N₁ u v =
              (if ∀ b : S₁B, b.1 ∉ S₀B → eConf₁ u b = eConf₁ v b
                then N₀B (fun s ↦ eConf₁ u ⟨s.1, hS₀BS₁B s.2⟩)
                         (fun s ↦ eConf₁ v ⟨s.1, hS₀BS₁B s.2⟩)
                else 0) := by
            intro u v
            dsimp only [N₁, N₀B, Matrix.of_apply]
            have hiff0 : (∀ b : S₁, b.1 ∉ S₀ → u b = v b) ↔
                (∀ b : S₁B, b.1 ∉ S₀B → eConf₁ u b = eConf₁ v b) :=
              ⟨fun hu b hb ↦ hu (e₁ b) (by simpa [S₀B, e₁] using hb), fun hu b hb ↦ by
                simpa [eConf₁] using hu (e₁.symm b) (by simpa [S₀B, e₁] using hb)⟩
            by_cases h0 : ∀ b : S₁, b.1 ∉ S₀ → u b = v b
            · refine (ite_eq_left_of_eq_true _ _ (eq_true h0)).trans
                (Eq.trans (by congr 1)
                  (ite_eq_left_of_eq_true _ _ (eq_true (hiff0.mp h0))).symm)
            · exact (ite_eq_right_of_eq_false _ _ (eq_false h0)).trans
                (ite_eq_right_of_eq_false _ _ (eq_false (mt hiff0.mpr h0))).symm
          dsimp only [M₁]
          change (L_top_S₁ᴴ * N₁ * L_top_S₁) _ _ =
            (LB_S₁Bᴴ * (Matrix.of fun (u v : S₁B → ZMod k) ↦
              if ∀ b : S₁B, b.1 ∉ S₀B → u b = v b
              then N₀B (fun s ↦ u ⟨s.1, hS₀BS₁B s.2⟩) (fun s ↦ v ⟨s.1, hS₀BS₁B s.2⟩)
              else 0) * LB_S₁B) _ _
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
          refine Fintype.sum_equiv eConf₁ _ _ fun u ↦ ?_
          have hx_e : eConf₁ (fun s : S₁ ↦ x ⟨s.1, hS₁B₀ s.2⟩) = fun b : S₁B ↦ x b.1 := rfl
          have hy_e : eConf₁ (fun s : S₁ ↦ y ⟨s.1, hS₁B₀ s.2⟩) = fun b : S₁B ↦ y b.1 := rfl
          rw [hL_eq u (fun s ↦ y ⟨s.1, hS₁B₀ s.2⟩), hy_e]
          congr 1
          refine Fintype.sum_equiv eConf₁ _ _ fun v ↦ ?_
          rw [hL_eq v (fun s ↦ x ⟨s.1, hS₁B₀ s.2⟩), hx_e, hN₁_eq v u]
          exact congrArg (_ * ·) (ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))
        · exact (ite_eq_right_of_eq_false _ _ (eq_false h1)).trans
            (ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h1))).symm
      have hunfold : graphQaoaUnitary (q' + 1) G k β' γ' =
          L_top * graphQaoaUnitary q' G k (fun t ↦ β' t.castSucc) (fun t ↦ γ' t.castSucc) := rfl
      have hunfoldB : graphQaoaUnitary (q' + 1) (G.induce (B₀ : Set V)) k β' γ' =
          L_top_B₀ * graphQaoaUnitary q' (G.induce (B₀ : Set V)) k
            (fun t ↦ β' t.castSucc) (fun t ↦ γ' t.castSucc) := rfl
      rw [hunfold, hunfoldB, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc L_topᴴ, ← Matrix.mul_assoc (L_topᴴ * liftSubOp S₀ N), hstep1,
        ← Matrix.mul_assoc, hstep2]
      congr 1; rw [Matrix.conjTranspose_mul, hM₁B_eq]; simp only [Matrix.mul_assoc]
  intro B hSB MB
  have hOp_p := hOp p S B hSB subset_rfl β γ M
  rw [stateExpect_eq, stateExpect_eq]
  unfold graphQaoaState
  have h1 :
      star (graphQaoaUnitary p G k β γ *ᵥ plusPowVecV V k) ⬝ᵥ
          (liftSubOp S M *ᵥ (graphQaoaUnitary p G k β γ *ᵥ plusPowVecV V k)) =
      star (plusPowVecV V k) ⬝ᵥ
          (((graphQaoaUnitary p G k β γ)ᴴ * liftSubOp S M * graphQaoaUnitary p G k β γ) *ᵥ
            plusPowVecV V k) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 :
      star (graphQaoaUnitary p (G.induce (B : Set V)) k β γ *ᵥ plusPowVecV (B : Set V) k) ⬝ᵥ
          (MB *ᵥ (graphQaoaUnitary p (G.induce (B : Set V)) k β γ *ᵥ plusPowVecV (B : Set V) k)) =
      star (plusPowVecV B k) ⬝ᵥ
          (((graphQaoaUnitary p (G.induce (B : Set V)) k β γ)ᴴ * MB *
            graphQaoaUnitary p (G.induce (B : Set V)) k β γ) *ᵥ plusPowVecV B k) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rfl
  rw [h1, h2, hOp_p, plusPowVecV_expect_liftSubOp]

/-- Exact localization of `graphEdgeExpect` to the $p$-local neighborhood `N_p(u, v)`
(`main.tex:580`). -/
theorem graphEdgeExpect_eq_edgeNeighborhood (p : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] (u v : V)
    [Fintype (edgeNeighborhoodVerts G p u v)]
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    graphEdgeExpect p G k u v β γ =
      graphEdgeExpect p (edgeNeighborhood G p u v) k
        ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩
        ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩ β γ := by
  classical
  let S : Finset V := {u, v}
  let B : Finset V := ballFinset G p S
  have hB_set : (B : Set V) = edgeNeighborhoodVerts G p u v := by
    ext w
    simp [B, ballFinset, S, mem_edgeNeighborhoodVerts_iff]
  have huS : u ∈ S := by simp [S]
  have hvS : v ∈ S := by simp [S]
  have huB : u ∈ B := by
    rw [← Finset.mem_coe, hB_set]; exact left_mem_edgeNeighborhoodVerts G p u v
  have hvB : v ∈ B := by
    rw [← Finset.mem_coe, hB_set]; exact right_mem_edgeNeighborhoodVerts G p u v
  let M : Matrix (S → ZMod k) (S → ZMod k) ℂ :=
    Matrix.diagonal fun x ↦ if x ⟨u, huS⟩ ≠ x ⟨v, hvS⟩ then 1 else 0
  have hlift : liftSubOp S M = graphEdgeTerm k u v := by
    ext x y
    simp only [liftSubOp, M, graphEdgeTerm, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      split_ifs with hrest hS_eq
      · exfalso; apply hxy; ext w
        by_cases hw : w ∈ S
        · exact congrFun hS_eq ⟨w, hw⟩
        · exact hrest w hw
      · rfl
      · rfl
      · rfl
  have hloc := stateExpect_liftSubOp_locality p G k β γ S M
  have hMB :
      (Matrix.of fun x y : B → ZMod k ↦
        if ∀ b : B, b.1 ∉ S → x b = y b
        then M (fun s ↦ x ⟨s.1, by
          have h1 : ∀ s ∈ S, s ∈ B := fun s hs ↦ by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption
          exact h1 s.1 s.2⟩) (fun s ↦ y ⟨s.1, by
          have h1 : ∀ s ∈ S, s ∈ B := fun s hs ↦ by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption
          exact h1 s.1 s.2⟩)
        else 0) = graphEdgeTerm k (⟨u, huB⟩ : B) (⟨v, hvB⟩ : B) := by
    ext x y
    simp only [M, graphEdgeTerm, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      split_ifs with hrest hS_eq
      · exfalso; apply hxy; ext b
        by_cases hb : b.1 ∈ S
        · exact congrFun hS_eq ⟨b.1, hb⟩
        · exact hrest b hb
      · rfl
      · rfl
      · rfl
  have hstep : graphEdgeExpect p G k u v β γ =
      graphEdgeExpect p (G.induce (B : Set V)) k ⟨u, huB⟩ ⟨v, hvB⟩ β γ := by
    unfold graphEdgeExpect
    rw [← hlift]
    dsimp only at hloc
    rw [hloc, hMB]
  rw [hstep]
  let φB : G.induce (B : Set V) ≃g edgeNeighborhood G p u v :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1, hB_set ▸ x.2⟩
          invFun := fun x ↦ ⟨x.1, hB_set.symm ▸ x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact graphEdgeExpect_congr p φB k ⟨u, huB⟩ ⟨v, hvB⟩ β γ

/-! ### Central Edge Uniqueness on `T_{p,d}` and Universal Tree Expectation `C_T(θ)` -/

/-- The universal tree local expectation `C_T(θ) = ⟨ψ_{T_{p,d}}(θ) | C_{i',j'} | ψ_{T_{p,d}}(θ)⟩`
(`main.tex:588`). -/
noncomputable def treeLocalExpect (p d k : ℕ) [NeZero k]
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) : ℝ :=
  graphEdgeExpect p (regularEdgeTree p d) k (regularEdgeTreeLeft p d) (regularEdgeTreeRight p d) β γ

/-- Distance bound from any vertex of `regularEdgeTree p d` to its own side's root. -/
private theorem regularEdgeTree_edist_to_root_le (p d : ℕ) (v : RegularEdgeTreeVert p d) :
    (regularEdgeTree p d).edist v (v.1, ⟨⟨0, Nat.zero_lt_succ p⟩, Fin.elim0⟩) ≤ (v.2.1.1 : ℕ∞) := by
  rcases v with ⟨b, ⟨⟨r, hr⟩, f⟩⟩
  induction r with
  | zero =>
    have hf : f = Fin.elim0 := by ext i; exact Fin.elim0 i
    subst hf
    simp [SimpleGraph.edist_self]
  | succ r ih =>
    let parent : RegularEdgeTreeVert p d :=
      (b, ⟨⟨r, by omega⟩, fun i ↦ f ⟨i.1, by have := i.2; dsimp at this ⊢; omega⟩⟩)
    have hadj : (regularEdgeTree p d).Adj parent (b, ⟨⟨r + 1, hr⟩, f⟩) := by
      rw [regularEdgeTree_adj_iff]
      refine Or.inr (Or.inr (Or.inl ?_))
      rw [isTreeChild_iff]
      exact ⟨rfl, rfl, fun _ ↦ rfl⟩
    have h1 : (regularEdgeTree p d).edist (b, ⟨⟨r + 1, hr⟩, f⟩) parent = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm
    have h2 := ih (by omega) (fun i ↦ f ⟨i.1, by have := i.2; dsimp at this ⊢; omega⟩)
    calc (regularEdgeTree p d).edist (b, ⟨⟨r + 1, hr⟩, f⟩)
            (b, ⟨⟨0, Nat.zero_lt_succ p⟩, Fin.elim0⟩)
        ≤ (regularEdgeTree p d).edist (b, ⟨⟨r + 1, hr⟩, f⟩) parent +
          (regularEdgeTree p d).edist parent (b, ⟨⟨0, Nat.zero_lt_succ p⟩, Fin.elim0⟩) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (r : ℕ∞) := by rw [h1]; exact add_le_add_right h2 1
      _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Potential function measuring signed height across the central edge of `T_{p,d}`:
for a fixed target side `b₀`, vertices on side `b₀` have potential `-(r : ℤ)` and vertices
on side `!b₀` have potential `(r : ℤ) + 1`. Adjacent vertices change potential by at most `1`. -/
private theorem regularEdgeTree_pot_step {p d : ℕ} (b₀ : Bool) {u v : RegularEdgeTreeVert p d}
    (h : (regularEdgeTree p d).Adj u v) :
    let pot : RegularEdgeTreeVert p d → ℤ :=
      fun x ↦ if x.1 = b₀ then -(x.2.1.1 : ℤ) else (x.2.1.1 : ℤ) + 1
    |pot u - pot v| ≤ 1 := by
  intro pot
  rw [regularEdgeTree_adj_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hc | hc
  · cases b₀ <;> simp [pot, regularEdgeTreeLeft_eq, regularEdgeTreeRight_eq]
  · cases b₀ <;> simp [pot, regularEdgeTreeLeft_eq, regularEdgeTreeRight_eq]
  · rcases (isTreeChild_iff _ _).mp hc with ⟨hside, hlen, _⟩
    have hZ : (v.2.1.1 : ℤ) = (u.2.1.1 : ℤ) + 1 := by exact_mod_cast hlen.symm
    by_cases hb : u.1 = b₀ <;>
      (simp only [pot, ← hside, hb, ↓reduceIte, hZ, abs_le]; constructor <;> linarith)
  · rcases (isTreeChild_iff _ _).mp hc with ⟨hside, hlen, _⟩
    have hZ : (u.2.1.1 : ℤ) = (v.2.1.1 : ℤ) + 1 := by exact_mod_cast hlen.symm
    by_cases hb : u.1 = b₀ <;>
      (simp only [pot, hside, hb, ↓reduceIte, hZ, abs_le]; constructor <;> linarith)

/-- Every walk from `u` on side `!b₀` at depth `r` to `w` on side `b₀` at depth `s` in
`regularEdgeTree p d` has length at least `r + 1 + s`. -/
private theorem regularEdgeTree_walk_length_ge {p d : ℕ} {u w : RegularEdgeTreeVert p d}
    (hdiff : u.1 ≠ w.1) (W : (regularEdgeTree p d).Walk u w) :
    u.2.1.1 + 1 + w.2.1.1 ≤ W.length := by
  let b₀ := w.1
  let pot : RegularEdgeTreeVert p d → ℤ :=
    fun x ↦ if x.1 = b₀ then -(x.2.1.1 : ℤ) else (x.2.1.1 : ℤ) + 1
  have hstep : ∀ {a b : RegularEdgeTreeVert p d} (W' : (regularEdgeTree p d).Walk a b),
      pot a - pot b ≤ (W'.length : ℤ) := by
    intro a b W'
    induction W' with
    | nil => simp
    | cons hadj _ ih =>
      have hs := (abs_le.mp (regularEdgeTree_pot_step b₀ hadj)).2
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have h1 := hstep W
  have hu : pot u = (u.2.1.1 : ℤ) + 1 := by simp [pot, b₀, hdiff]
  have hw : pot w = -(w.2.1.1 : ℤ) := by simp [pot, b₀]
  rw [hu, hw] at h1
  omega

/-- Eccentricity characterization of the central endpoints of `regularEdgeTree p d` (`d ≥ 2`):
a vertex `v` has `edist v w ≤ p + 1` for all `w` iff `v` is one of the two central endpoints. -/
theorem regularEdgeTree_center_iff {p d : ℕ} (hd : 2 ≤ d) (v : RegularEdgeTreeVert p d) :
    (∀ w : RegularEdgeTreeVert p d, (regularEdgeTree p d).edist v w ≤ ((p + 1 : ℕ) : ℕ∞)) ↔
      v = regularEdgeTreeLeft p d ∨ v = regularEdgeTreeRight p d := by
  constructor
  · intro hall
    have h0 : Fin (d - 1) := ⟨0, by omega⟩
    let oppLeaf : RegularEdgeTreeVert p d :=
      (!v.1, ⟨⟨p, Nat.lt_succ_self p⟩, fun _ ↦ h0⟩)
    have hle := hall oppLeaf
    have hne_top : (regularEdgeTree p d).edist v oppLeaf ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hle
    obtain ⟨W, hW⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hdiff : v.1 ≠ oppLeaf.1 := by cases hb : v.1 <;> simp [oppLeaf, hb]
    have hge := regularEdgeTree_walk_length_ge hdiff W
    have hWle : W.length ≤ p + 1 := by
      have : (W.length : ℕ∞) ≤ ((p + 1 : ℕ) : ℕ∞) := by rwa [← hW] at hle
      exact_mod_cast this
    have hr0 : v.2.1.1 = 0 := by dsimp [oppLeaf] at hge; omega
    rcases v with ⟨b, ⟨⟨r, hr⟩, f⟩⟩
    dsimp only at hr0
    subst hr0
    have hf : f = Fin.elim0 := by ext i; exact Fin.elim0 i
    subst hf
    cases b
    · exact Or.inl (regularEdgeTreeLeft_eq p d).symm
    · exact Or.inr (regularEdgeTreeRight_eq p d).symm
  · have hbound : ∀ (r₁ r₂ w : RegularEdgeTreeVert p d),
        (regularEdgeTree p d).Adj r₁ r₂ →
        ((regularEdgeTree p d).edist w r₁ ≤ (w.2.1.1 : ℕ∞) ∨
          (regularEdgeTree p d).edist w r₂ ≤ (w.2.1.1 : ℕ∞)) →
        (regularEdgeTree p d).edist r₁ w ≤ ((p + 1 : ℕ) : ℕ∞) := by
      intro r₁ r₂ w hadj hor
      have hw_le : w.2.1.1 ≤ p := Nat.lt_succ_iff.mp w.2.1.2
      rcases hor with h1 | h2
      · rw [SimpleGraph.edist_comm]
        exact h1.trans (by exact_mod_cast (show w.2.1.1 ≤ p + 1 by omega))
      · have hedge : (regularEdgeTree p d).edist r₁ r₂ = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj
        calc (regularEdgeTree p d).edist r₁ w
            ≤ (regularEdgeTree p d).edist r₁ r₂ + (regularEdgeTree p d).edist r₂ w :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + (w.2.1.1 : ℕ∞) := by
              rw [hedge, SimpleGraph.edist_comm]; exact add_le_add_right h2 1
          _ ≤ ((p + 1 : ℕ) : ℕ∞) := by exact_mod_cast (show 1 + w.2.1.1 ≤ p + 1 by omega)
    have hside : ∀ w : RegularEdgeTreeVert p d,
        (regularEdgeTree p d).edist w (regularEdgeTreeLeft p d) ≤ (w.2.1.1 : ℕ∞) ∨
        (regularEdgeTree p d).edist w (regularEdgeTreeRight p d) ≤ (w.2.1.1 : ℕ∞) := by
      intro w
      have hw := regularEdgeTree_edist_to_root_le p d w
      cases hb : w.1
      · exact Or.inl (by simpa [regularEdgeTreeLeft_eq, hb] using hw)
      · exact Or.inr (by simpa [regularEdgeTreeRight_eq, hb] using hw)
    rintro (rfl | rfl) w
    · exact hbound _ _ w (regularEdgeTree_adj_roots p d) (hside w)
    · exact hbound _ _ w (regularEdgeTree_adj_roots p d).symm (hside w).symm

/-- For any edge `(u, v)` of `G`, distances from `u` or `v` inside `N_p(u, v)` are bounded
by `p + 1`. -/
private theorem edgeNeighborhood_edist_le_succ {V : Type*} (G : SimpleGraph V) (p : ℕ)
    {u v : V} (huv : G.Adj u v) (w : edgeNeighborhoodVerts G p u v) :
    (edgeNeighborhood G p u v).edist ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩ w ≤
      ((p + 1 : ℕ) : ℕ∞) ∧
    (edgeNeighborhood G p u v).edist ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩ w ≤
      ((p + 1 : ℕ) : ℕ∞) := by
  have hlift_walk : ∀ (a : V) (ha : a = u ∨ a = v) (b : V) (W : G.Walk b a),
      W.length ≤ p →
      ∃ (hb : b ∈ edgeNeighborhoodVerts G p u v),
        (edgeNeighborhood G p u v).edist
          ⟨b, hb⟩
          ⟨a, ha.elim (fun h ↦ h ▸ left_mem_edgeNeighborhoodVerts G p u v)
                (fun h ↦ h ▸ right_mem_edgeNeighborhoodVerts G p u v)⟩ ≤ (W.length : ℕ∞) := by
    intro a ha b W hlen
    induction W with
    | nil =>
      refine ⟨ha.elim (fun h ↦ h ▸ left_mem_edgeNeighborhoodVerts G p u v)
                (fun h ↦ h ▸ right_mem_edgeNeighborhoodVerts G p u v), by
        simp [SimpleGraph.edist_self]⟩
    | @cons x y z hxy W' ih =>
      have hlen' : W'.length ≤ p := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
      obtain ⟨hy, hdy⟩ := ih ha hlen'
      have hx_ed : G.edist x z ≤ (p : ℕ∞) :=
        (SimpleGraph.edist_le (SimpleGraph.Walk.cons hxy W')).trans (by exact_mod_cast hlen)
      have hx : x ∈ edgeNeighborhoodVerts G p u v := by
        rw [mem_edgeNeighborhoodVerts_iff]
        exact ha.elim (fun h ↦ Or.inl (h ▸ hx_ed)) (fun h ↦ Or.inr (h ▸ hx_ed))
      refine ⟨hx, ?_⟩
      have h1 : (edgeNeighborhood G p u v).edist ⟨x, hx⟩ ⟨y, hy⟩ = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr hxy
      calc (edgeNeighborhood G p u v).edist ⟨x, hx⟩ _
          ≤ (edgeNeighborhood G p u v).edist ⟨x, hx⟩ ⟨y, hy⟩ +
            (edgeNeighborhood G p u v).edist ⟨y, hy⟩ _ := SimpleGraph.edist_triangle
        _ ≤ 1 + (W'.length : ℕ∞) := by rw [h1]; exact add_le_add_right hdy 1
        _ = ((SimpleGraph.Walk.cons hxy W').length : ℕ∞) := by
            simp only [SimpleGraph.Walk.length_cons]; push_cast; ring
  have hedge_uv : (edgeNeighborhood G p u v).edist
      ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩
      ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩ = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr huv
  have hw := (mem_edgeNeighborhoodVerts_iff G p u v w.1).mp w.2
  rcases hw with hwu | hwv
  · obtain ⟨W, hW⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hwu)
    have hWle : W.length ≤ p := by exact_mod_cast (hW ▸ hwu)
    obtain ⟨_, hdu⟩ := hlift_walk u (Or.inl rfl) w.1 W hWle
    have hdu' : (edgeNeighborhood G p u v).edist ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩ w ≤
        (p : ℕ∞) := by
      rw [SimpleGraph.edist_comm]
      exact hdu.trans (by exact_mod_cast hWle)
    refine ⟨hdu'.trans (by exact_mod_cast Nat.le_succ p), ?_⟩
    calc (edgeNeighborhood G p u v).edist ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩ w
        ≤ (edgeNeighborhood G p u v).edist ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩
            ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩ +
          (edgeNeighborhood G p u v).edist ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩ w :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (p : ℕ∞) := by
          rw [SimpleGraph.edist_comm, hedge_uv]; exact add_le_add_right hdu' 1
      _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; ring
  · obtain ⟨W, hW⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hwv)
    have hWle : W.length ≤ p := by exact_mod_cast (hW ▸ hwv)
    obtain ⟨_, hdv⟩ := hlift_walk v (Or.inr rfl) w.1 W hWle
    have hdv' : (edgeNeighborhood G p u v).edist ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩ w ≤
        (p : ℕ∞) := by
      rw [SimpleGraph.edist_comm]
      exact hdv.trans (by exact_mod_cast hWle)
    refine ⟨?_, hdv'.trans (by exact_mod_cast Nat.le_succ p)⟩
    calc (edgeNeighborhood G p u v).edist ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩ w
        ≤ (edgeNeighborhood G p u v).edist ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩
            ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩ +
          (edgeNeighborhood G p u v).edist ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩ w :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (p : ℕ∞) := by rw [hedge_uv]; exact add_le_add_right hdv' 1
      _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Any edge `(u, v)` whose $p$-local neighborhood is isomorphic to `T_{p,d}` (`d ≥ 2`) has
local QAOA expectation equal to the universal tree function `treeLocalExpect p d k β γ`
(`main.tex:588-589`). -/
theorem graphEdgeExpect_eq_treeLocalExpect (p d : ℕ) (hd : 2 ≤ d)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) [NeZero k]
    {u v : V} (huv : G.Adj u v) (htree : isTreeNeighborhood G p d s(u, v))
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    graphEdgeExpect p G k u v β γ = treeLocalExpect p d k β γ := by
  classical
  rw [graphEdgeExpect_eq_edgeNeighborhood]
  obtain ⟨φ⟩ := (isTreeNeighborhood_mk G p d u v).mp htree
  rw [graphEdgeExpect_congr p φ k _ _ β γ]
  let u₀ : edgeNeighborhoodVerts G p u v := ⟨u, left_mem_edgeNeighborhoodVerts G p u v⟩
  let v₀ : edgeNeighborhoodVerts G p u v := ⟨v, right_mem_edgeNeighborhoodVerts G p u v⟩
  have hmap_edist : ∀ (a b : edgeNeighborhoodVerts G p u v),
      (regularEdgeTree p d).edist (φ a) (φ b) ≤ (edgeNeighborhood G p u v).edist a b := by
    intro a b
    by_cases htop : (edgeNeighborhood G p u v).edist a b = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨W, hW⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      rw [← hW, ← SimpleGraph.Walk.length_map φ.toHom W]
      exact SimpleGraph.edist_le (W.map φ.toHom)
  have hu_ecc : ∀ w : RegularEdgeTreeVert p d,
      (regularEdgeTree p d).edist (φ u₀) w ≤ ((p + 1 : ℕ) : ℕ∞) := fun w ↦ by
    have h1 := hmap_edist u₀ (φ.symm w)
    rw [φ.apply_symm_apply] at h1
    exact h1.trans (edgeNeighborhood_edist_le_succ G p huv (φ.symm w)).1
  have hv_ecc : ∀ w : RegularEdgeTreeVert p d,
      (regularEdgeTree p d).edist (φ v₀) w ≤ ((p + 1 : ℕ) : ℕ∞) := fun w ↦ by
    have h1 := hmap_edist v₀ (φ.symm w)
    rw [φ.apply_symm_apply] at h1
    exact h1.trans (edgeNeighborhood_edist_le_succ G p huv (φ.symm w)).2
  have hu_ctr := (regularEdgeTree_center_iff hd (φ u₀)).mp hu_ecc
  have hv_ctr := (regularEdgeTree_center_iff hd (φ v₀)).mp hv_ecc
  have hne : φ u₀ ≠ φ v₀ := fun h ↦ huv.ne (congrArg Subtype.val (φ.injective h))
  unfold treeLocalExpect
  rcases hu_ctr with huL | huR <;> rcases hv_ctr with hvL | hvR
  · exact absurd (huL.trans hvL.symm) hne
  · rw [huL, hvR]
  · rw [huR, hvL, graphEdgeExpect_comm]
  · exact absurd (huR.trans hvR.symm) hne

/-- Universal tree approximation bound (`eq:universalbndctnb`, `main.tex:585-587`):
for any $d$-regular graph `G` (`d ≥ 2`),
`|E_G(β, γ) - (nd / 2) * C_T(β, γ)| ≤ n_{T_{p,d}}(G)`. -/
theorem abs_qaoaEnergy_sub_treeLocalExpect_le (p d : ℕ) (hd : 2 ≤ d)
    {n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) (hreg : IsDRegular G d)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    |qaoaEnergy p G k β γ - ((n * d : ℝ) / 2) * treeLocalExpect p d k β γ| ≤
      (nonTreeEdgeCount G p d : ℝ) := by
  classical
  have hcards : (G.edgeFinset.card : ℝ) = (n * d : ℝ) / 2 := by
    have h2 : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (n * d : ℝ) := by
      exact_mod_cast two_mul_card_edgeFinset_of_isRegularOfDegree G ((isDRegular_iff G d).mp hreg)
    linarith
  rw [qaoaEnergy_eq_sum_edgeFinset, ← hcards]
  rw [show (G.edgeFinset.card : ℝ) * treeLocalExpect p d k β γ =
      ∑ _e ∈ G.edgeFinset, treeLocalExpect p d k β γ by simp, ← Finset.sum_sub_distrib]
  have htree_bounds := graphEdgeExpect_bounds p (regularEdgeTree p d) k
    (regularEdgeTreeLeft p d) (regularEdgeTreeRight p d) β γ
  have hsplit :
      (∑ e ∈ G.edgeFinset,
        (Sym2.lift ⟨fun u v ↦ graphEdgeExpect p G k u v β γ,
          fun u v ↦ graphEdgeExpect_comm p G k u v β γ⟩ e - treeLocalExpect p d k β γ)) =
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ isTreeNeighborhood G p d e),
        (Sym2.lift ⟨fun u v ↦ graphEdgeExpect p G k u v β γ,
          fun u v ↦ graphEdgeExpect_comm p G k u v β γ⟩ e - treeLocalExpect p d k β γ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
    have htree : isTreeNeighborhood G p d e := by
      by_contra hnt; exact hnot (Finset.mem_filter.mpr ⟨he, hnt⟩)
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      rw [graphEdgeExpect_eq_treeLocalExpect p d hd G k (SimpleGraph.mem_edgeFinset.mp he) htree,
        sub_self]
  rw [hsplit]
  calc |∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ isTreeNeighborhood G p d e),
          (Sym2.lift ⟨fun u v ↦ graphEdgeExpect p G k u v β γ,
            fun u v ↦ graphEdgeExpect_comm p G k u v β γ⟩ e - treeLocalExpect p d k β γ)|
      ≤ ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ isTreeNeighborhood G p d e),
          |Sym2.lift ⟨fun u v ↦ graphEdgeExpect p G k u v β γ,
            fun u v ↦ graphEdgeExpect_comm p G k u v β γ⟩ e - treeLocalExpect p d k β γ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ G.edgeFinset.filter (fun e ↦ ¬ isTreeNeighborhood G p d e), (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.lift_mk]
          have hb := graphEdgeExpect_bounds p G k u v β γ
          unfold treeLocalExpect; rw [abs_le]
          constructor <;> linarith [hb.1, hb.2, htree_bounds.1, htree_bounds.2]
    _ = (nonTreeEdgeCount G p d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, nonTreeEdgeCount_eq_card]

/-- Anglewise uniformity between any two $d$-regular graphs `G₁, G₂` (`eq:gonetwotheta`,
`main.tex:597`): `|E_{G₁}(β, γ) - E_{G₂}(β, γ)| ≤ n_T(G₁) + n_T(G₂)`. -/
theorem abs_qaoaEnergy_sub_le (p d : ℕ) (hd : 2 ≤ d) {n k : ℕ} [NeZero k]
    (G₁ G₂ : SimpleGraph (Fin n)) (hreg₁ : IsDRegular G₁ d) (hreg₂ : IsDRegular G₂ d)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    |qaoaEnergy p G₁ k β γ - qaoaEnergy p G₂ k β γ| ≤
      (nonTreeEdgeCount G₁ p d : ℝ) + (nonTreeEdgeCount G₂ p d : ℝ) := by
  have h1 := abs_qaoaEnergy_sub_treeLocalExpect_le p d hd G₁ hreg₁ β γ
  have h2 := abs_qaoaEnergy_sub_treeLocalExpect_le p d hd G₂ hreg₂ β γ
  have htri := abs_sub_le (qaoaEnergy p G₁ k β γ)
    (((n * d : ℝ) / 2) * treeLocalExpect p d k β γ) (qaoaEnergy p G₂ k β γ)
  rw [abs_sub_comm (((n * d : ℝ) / 2) * treeLocalExpect p d k β γ)] at htri
  linarith

/-- Anglewise uniformity for two $T$-typical $d$-regular graphs (`eq:gonetwotheta`,
`main.tex:597`): `|E_{G₁}(β, γ) - E_{G₂}(β, γ)| < 2 n^B`. -/
theorem abs_qaoaEnergy_sub_lt_of_isTTypical (p d : ℕ) (hd : 2 ≤ d) {n k : ℕ} [NeZero k]
    (B : ℝ) (G₁ G₂ : SimpleGraph (Fin n)) (hreg₁ : IsDRegular G₁ d) (hreg₂ : IsDRegular G₂ d)
    (htyp₁ : IsTTypical G₁ p d B) (htyp₂ : IsTTypical G₂ p d B)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    |qaoaEnergy p G₁ k β γ - qaoaEnergy p G₂ k β γ| < 2 * (n : ℝ) ^ B := by
  linarith [abs_qaoaEnergy_sub_le p d hd G₁ G₂ hreg₁ hreg₂ β γ,
    (isTTypical_iff G₁ p d B).mp htyp₁, (isTTypical_iff G₂ p d B).mp htyp₂]

/-- Maximum-energy uniformity for two $T$-typical $d$-regular graphs (`eq:uniform_bound2`,
`main.tex:593`): `|max_θ E_{G₁}(θ) - max_θ E_{G₂}(θ)| < 2 n^B`. -/
theorem abs_maxQaoaEnergy_sub_lt_of_isTTypical (p d : ℕ) (hd : 2 ≤ d) {n k : ℕ} [NeZero k]
    (B : ℝ) (G₁ G₂ : SimpleGraph (Fin n)) (hreg₁ : IsDRegular G₁ d) (hreg₂ : IsDRegular G₂ d)
    (htyp₁ : IsTTypical G₁ p d B) (htyp₂ : IsTTypical G₂ p d B) :
    |maxQaoaEnergy p G₁ k - maxQaoaEnergy p G₂ k| < 2 * (n : ℝ) ^ B := by
  obtain ⟨β₁, γ₁, hmax₁⟩ := exists_qaoaEnergy_eq_maxQaoaEnergy (p := p) (k := k) G₁
  obtain ⟨β₂, γ₂, hmax₂⟩ := exists_qaoaEnergy_eq_maxQaoaEnergy (p := p) (k := k) G₂
  have h12 := abs_qaoaEnergy_sub_lt_of_isTTypical p d hd B G₁ G₂ hreg₁ hreg₂ htyp₁ htyp₂ β₁ γ₁
  have h21 := abs_qaoaEnergy_sub_lt_of_isTTypical p d hd B G₁ G₂ hreg₁ hreg₂ htyp₁ htyp₂ β₂ γ₂
  rw [abs_lt] at h12 h21 ⊢
  constructor <;> linarith [qaoaEnergy_le_maxQaoaEnergy G₁ β₂ γ₂,
    qaoaEnergy_le_maxQaoaEnergy G₂ β₁ γ₁]

end Papers.arxiv_2011_13420

end
