module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zuzana Došlá, Serena Matucci, and Pavel Řehák, "Decaying positive global solutions of second order
difference equations with mean curvature operator", arXiv:2011.12048 (v1),
https://arxiv.org/abs/2011.12048, DOI 10.14232/ejqtde.2020.1.72. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Papers.arxiv_2011_12048.Defs

import PaperLib.Topology.FixedPoint.FanGlicksberg

/-!
# Fréchet Space Compactness and Schauder Linearization Fixed-Point Theorem

This module formalizes the first half of Section 4 of Došlá–Matucci–Řehák (`arXiv:2011.12048v1`,
lines 507–581):
1. The Fréchet sequence space $\mathbb{X} = \{u : \mathbb{Z}_m \to \mathbb{R}\}$ (`SeqFrom m`)
   with the topology of pointwise convergence on $\mathbb{Z}_m$, together with restriction/extension
   bridges (`restrictFrom`, `extendZeroFrom`) and the discrete forward difference `seqFwdDiff`.
2. Equiboundedness on compact subsets of $\mathbb{Z}_m$ (`IsEquiboundedOnCompact`), equivalence
   with coordinatewise boundedness and von Neumann boundedness, discrete Arzelà–Ascoli / Tychonoff
   relative compactness (`IsEquiboundedOnCompact.isCompact_closure`), and boundedness of forward
   differences (`IsEquiboundedOnCompact.image_seqFwdDiff`).
3. The Schauder linearization fixed-point theorem (Theorem 3) for functional
   boundary value problems (`IsFuncBVPSol`, `IsLinFuncBVPSol`), proved via closed-graph continuity
   on $\overline{T(\Omega)}$ and Tychonoff's fixed-point theorem in locally convex spaces
   (`exists_isFixedPt_of_locallyConvexSpace`).

## Main declarations

* `Papers.arxiv_2011_12048.SeqFrom`, `Papers.arxiv_2011_12048.restrictFrom`,
  `Papers.arxiv_2011_12048.extendZeroFrom`, `Papers.arxiv_2011_12048.seqFwdDiff`: the Fréchet
  sequence space on $\mathbb{Z}_m$, its bridge maps to `ℕ → ℝ`, and the forward difference on
  `SeqFrom m`.
* `Papers.arxiv_2011_12048.IsEquiboundedOnCompact`: equiboundedness on compact subsets of
  $\mathbb{Z}_m$, with equivalences to coordinatewise and von Neumann boundedness.
* `Papers.arxiv_2011_12048.IsEquiboundedOnCompact.isCompact_closure`,
  `Papers.arxiv_2011_12048.IsEquiboundedOnCompact.isCompact_of_isClosed`,
  `Papers.arxiv_2011_12048.IsEquiboundedOnCompact.image_seqFwdDiff`: relative compactness of bounded
  sets in `SeqFrom m` and boundedness of their forward-difference images.
* `Papers.arxiv_2011_12048.IsFuncBVPSol`, `Papers.arxiv_2011_12048.IsLinFuncBVPSol`: the functional
  BVP Eq. (15) and its linearized BVP Eq. (16) on `SeqFrom m`.
* `Papers.arxiv_2011_12048.exists_isFuncBVPSol_of_operator`,
  `Papers.arxiv_2011_12048.exists_isFuncBVPSol_of_linearization`,
  `Papers.arxiv_2011_12048.exists_nat_bvp_of_linearization`: Theorem 3 in explicit
  operator form, existential-uniqueness form, and `ℕ → ℝ` bridge form.

## Source correspondence

* `main.tex`, Section 4 (lines 507–581):
  * $\mathbb{X} = \{u : \mathbb{Z}_m \to \mathbb{R}\}$ (lines 509–513):
    `Papers.arxiv_2011_12048.SeqFrom`.
  * Equiboundedness on compact subsets and discrete Arzelà–Ascoli compactness (lines 516–522):
    `Papers.arxiv_2011_12048.IsEquiboundedOnCompact`,
    `Papers.arxiv_2011_12048.isEquiboundedOnCompact_iff_forall_coord_bounded`,
    `Papers.arxiv_2011_12048.IsEquiboundedOnCompact.isCompact_closure`,
    `Papers.arxiv_2011_12048.IsEquiboundedOnCompact.isCompact_of_isClosed`.
  * Boundedness of $\Omega^\Delta$ (lines 523–529):
    `Papers.arxiv_2011_12048.IsEquiboundedOnCompact.image_seqFwdDiff`.
  * Theorem 3 (Eq. (15)–(16), lines 547–581):
    `Papers.arxiv_2011_12048.IsFuncBVPSol`, `Papers.arxiv_2011_12048.IsLinFuncBVPSol`,
    `Papers.arxiv_2011_12048.exists_isFuncBVPSol_of_operator`,
    `Papers.arxiv_2011_12048.exists_isFuncBVPSol_of_linearization`,
    `Papers.arxiv_2011_12048.exists_nat_bvp_of_linearization`.
    Note: continuity of $g$ is omitted from the Theorem 3 hypotheses as it follows from continuity
    of $G$ and the diagonal identity $G(k, q, q) = g(k, q)$
    (`Papers.arxiv_2011_12048.continuous_uncurry_diag_of_continuous`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2011_12048

/-! ### 1. The Fréchet Space `SeqFrom m` and Sequence Bridges -/

/-- The Fréchet space `𝕏 = {u : ℤ_m → ℝ}` of all real sequences on `ℤ_m = [m, ∞)`, endowed with
Mathlib's canonical product topology of pointwise convergence on `Set.Ici m`. -/
abbrev SeqFrom (m : ℕ) : Type :=
  Set.Ici m → ℝ

/-- Restricts a sequence `x : ℕ → ℝ` to `SeqFrom m = (Set.Ici m → ℝ)`. -/
def restrictFrom (m : ℕ) (x : ℕ → ℝ) : SeqFrom m :=
  fun k ↦ x k.1

/-- Definitional unfolding of `restrictFrom`. -/
theorem restrictFrom_def (m : ℕ) (x : ℕ → ℝ) :
    restrictFrom m x = fun k : Set.Ici m ↦ x k.1 := by
  rfl

/-- Evaluation formula for `restrictFrom`. -/
@[simp, grind =]
theorem restrictFrom_apply (m : ℕ) (x : ℕ → ℝ) (k : Set.Ici m) :
    restrictFrom m x k = x k.1 := by
  rfl

/-- Extends a sequence `u : SeqFrom m` to `ℕ → ℝ` by `0` on `[0, m)`. -/
def extendZeroFrom (m : ℕ) (u : SeqFrom m) : ℕ → ℝ :=
  fun k ↦ if h : m ≤ k then u ⟨k, h⟩ else 0

/-- Definitional unfolding of `extendZeroFrom`. -/
theorem extendZeroFrom_def (m : ℕ) (u : SeqFrom m) :
    extendZeroFrom m u = fun k ↦ if h : m ≤ k then u ⟨k, h⟩ else 0 := by
  rfl

/-- Evaluation of `extendZeroFrom` at indices `k ≥ m`. -/
theorem extendZeroFrom_of_ge {m k : ℕ} (u : SeqFrom m) (hk : m ≤ k) :
    extendZeroFrom m u k = u ⟨k, hk⟩ := by
  rw [extendZeroFrom_def]
  exact dite_eq_left hk

/-- Evaluation of `extendZeroFrom` at a subtype index `k : Set.Ici m`. -/
@[simp, grind =]
theorem extendZeroFrom_coe {m : ℕ} (u : SeqFrom m) (k : Set.Ici m) :
    extendZeroFrom m u k.1 = u k := by
  rw [extendZeroFrom_def]
  exact dite_eq_left k.2

/-- Evaluation of `extendZeroFrom` at indices `k < m`. -/
theorem extendZeroFrom_of_lt {m k : ℕ} (u : SeqFrom m) (hk : k < m) :
    extendZeroFrom m u k = 0 := by
  rw [extendZeroFrom_def]
  exact dite_eq_right (not_le_of_gt hk)

/-- Restricting the zero-extension of `u : SeqFrom m` recovers `u`. -/
@[simp, grind =]
theorem restrictFrom_extendZeroFrom (m : ℕ) (u : SeqFrom m) :
    restrictFrom m (extendZeroFrom m u) = u := by
  ext k
  exact extendZeroFrom_coe u k

/-- For `x : ℕ → ℝ`, `extendZeroFrom m (restrictFrom m x)` agrees with `x` on `[m, ∞)`. -/
theorem extendZeroFrom_restrictFrom_of_ge {m k : ℕ} (x : ℕ → ℝ) (hk : m ≤ k) :
    extendZeroFrom m (restrictFrom m x) k = x k :=
  extendZeroFrom_of_ge (restrictFrom m x) hk

/-- For `x : ℕ → ℝ` and `k ≥ m`, `fwdDiff (extendZeroFrom m (restrictFrom m x)) k = fwdDiff x k`. -/
theorem fwdDiff_extendZeroFrom_restrictFrom_of_ge {m k : ℕ} (x : ℕ → ℝ) (hk : m ≤ k) :
    fwdDiff (extendZeroFrom m (restrictFrom m x)) k = fwdDiff x k := by
  rw [fwdDiff_apply, fwdDiff_apply, extendZeroFrom_restrictFrom_of_ge x (Nat.le_succ_of_le hk),
    extendZeroFrom_restrictFrom_of_ge x hk]

/-- Continuity of the restriction map `restrictFrom m : (ℕ → ℝ) → SeqFrom m`. -/
theorem continuous_restrictFrom (m : ℕ) : Continuous (restrictFrom m) :=
  continuous_pi fun k ↦ continuous_apply k.1

/-- Continuity of the zero-extension map `extendZeroFrom m : SeqFrom m → (ℕ → ℝ)`. -/
theorem continuous_extendZeroFrom (m : ℕ) : Continuous (extendZeroFrom m) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : m ≤ k
  · have heq : (fun u : SeqFrom m ↦ extendZeroFrom m u k) = fun u ↦ u ⟨k, hk⟩ :=
      funext fun u ↦ extendZeroFrom_of_ge u hk
    rw [heq]
    exact continuous_apply _
  · have heq : (fun u : SeqFrom m ↦ extendZeroFrom m u k) = fun _ ↦ 0 :=
      funext fun u ↦ extendZeroFrom_of_lt u (Nat.lt_of_not_ge hk)
    rw [heq]
    exact continuous_const

/-- Forward difference operator on `SeqFrom m`, `(seqFwdDiff u) k = u (k + 1) - u k`. -/
def seqFwdDiff {m : ℕ} (u : SeqFrom m) (k : Set.Ici m) : ℝ :=
  u ⟨k.1 + 1, Nat.le_succ_of_le k.2⟩ - u k

/-- Definitional unfolding of `seqFwdDiff`. -/
theorem seqFwdDiff_def {m : ℕ} (u : SeqFrom m) (k : Set.Ici m) :
    seqFwdDiff u k = u ⟨k.1 + 1, Nat.le_succ_of_le k.2⟩ - u k := by
  rfl

/-- Evaluation formula for the forward difference operator on `SeqFrom m`. -/
@[simp, grind =]
theorem seqFwdDiff_apply {m : ℕ} (u : SeqFrom m) (k : Set.Ici m) :
    seqFwdDiff u k = u ⟨k.1 + 1, Nat.le_succ_of_le k.2⟩ - u k := by
  rfl

/-- Compatibility of `seqFwdDiff` with `fwdDiff` via `extendZeroFrom`. -/
theorem seqFwdDiff_eq_fwdDiff_extendZeroFrom {m : ℕ} (u : SeqFrom m) (k : Set.Ici m) :
    seqFwdDiff u k = fwdDiff (extendZeroFrom m u) k.1 := by
  rw [seqFwdDiff_apply, fwdDiff_apply, extendZeroFrom_coe,
    extendZeroFrom_of_ge u (Nat.le_succ_of_le k.2)]

/-- Compatibility of `seqFwdDiff` with `fwdDiff` via `restrictFrom`. -/
theorem seqFwdDiff_restrictFrom {m : ℕ} (x : ℕ → ℝ) (k : Set.Ici m) :
    seqFwdDiff (restrictFrom m x) k = fwdDiff x k.1 := by
  rw [seqFwdDiff_apply, restrictFrom_apply, restrictFrom_apply, fwdDiff_apply]

/-- General compatibility between `seqFwdDiff` and `fwdDiff` for any `h : Set.Ici m → ℝ`
agreeing with `f : ℕ → ℝ` on `Set.Ici m`. -/
theorem seqFwdDiff_comp_eq_fwdDiff {m : ℕ} {h : Set.Ici m → ℝ} {f : ℕ → ℝ}
    (heq : ∀ k : Set.Ici m, h k = f k.1) (n : Set.Ici m) :
    seqFwdDiff h n = fwdDiff f n.1 := by
  rw [seqFwdDiff_apply, fwdDiff_apply, heq ⟨n.1 + 1, Nat.le_succ_of_le n.2⟩, heq n]

/-- Continuity of the `k`-th forward difference coordinate `u ↦ seqFwdDiff u k`. -/
theorem continuous_seqFwdDiff_apply {m : ℕ} (k : Set.Ici m) :
    Continuous (fun u : SeqFrom m ↦ seqFwdDiff u k) := by
  have heq : (fun u : SeqFrom m ↦ seqFwdDiff u k) =
      fun u ↦ u ⟨k.1 + 1, Nat.le_succ_of_le k.2⟩ - u k :=
    funext fun u ↦ seqFwdDiff_apply u k
  rw [heq]
  exact (continuous_apply _).sub (continuous_apply k)

/-- Continuity of the forward difference operator `seqFwdDiff : SeqFrom m → SeqFrom m`. -/
theorem continuous_seqFwdDiff {m : ℕ} : Continuous (seqFwdDiff (m := m)) :=
  continuous_pi continuous_seqFwdDiff_apply

/-- Compatibility of the linearized functional difference expression between `SeqFrom m` and
zero-extended sequences on `ℕ`. -/
theorem seqFwdDiff_linWeight_eq_fwdDiff {m : ℕ} (a : ℕ → ℝ) (J : ℝ → ℝ) (u y : SeqFrom m)
    (n : Set.Ici m) :
    seqFwdDiff (fun k : Set.Ici m ↦ a k.1 * J (seqFwdDiff u k) * seqFwdDiff y k) n =
      fwdDiff (fun k ↦ a k * J (fwdDiff (extendZeroFrom m u) k) *
        fwdDiff (extendZeroFrom m y) k) n.1 :=
  seqFwdDiff_comp_eq_fwdDiff (fun k ↦ by
    rw [seqFwdDiff_eq_fwdDiff_extendZeroFrom, seqFwdDiff_eq_fwdDiff_extendZeroFrom]) n

/-! ### 2. Equiboundedness, Discrete Arzelà–Ascoli Compactness, and `Ω^Δ` -/

/-- A subset `Ω ⊆ SeqFrom m` is bounded in the Fréchet space `𝕏` if its sequences are
equibounded on every compact subset `K ⊆ ℤ_m`. -/
def IsEquiboundedOnCompact {m : ℕ} (Ω : Set (SeqFrom m)) : Prop :=
  ∀ K : Set (Set.Ici m), IsCompact K → ∃ M : ℝ, ∀ u ∈ Ω, ∀ k ∈ K, |u k| ≤ M

/-- Definitional unfolding of `IsEquiboundedOnCompact`. -/
theorem isEquiboundedOnCompact_def {m : ℕ} (Ω : Set (SeqFrom m)) :
    IsEquiboundedOnCompact Ω ↔
      ∀ K : Set (Set.Ici m), IsCompact K → ∃ M : ℝ, ∀ u ∈ Ω, ∀ k ∈ K, |u k| ≤ M :=
  Iff.rfl

/-- Characterization of `IsEquiboundedOnCompact`. -/
@[simp, grind =]
theorem isEquiboundedOnCompact_iff {m : ℕ} (Ω : Set (SeqFrom m)) :
    IsEquiboundedOnCompact Ω ↔
      ∀ K : Set (Set.Ici m), IsCompact K → ∃ M : ℝ, ∀ u ∈ Ω, ∀ k ∈ K, |u k| ≤ M :=
  Iff.rfl

/-- A subset `Ω ⊆ SeqFrom m` is equibounded on compact subsets of `ℤ_m` if and only if it is
coordinatewise bounded at every `k ∈ ℤ_m`. -/
theorem isEquiboundedOnCompact_iff_forall_coord_bounded {m : ℕ} (Ω : Set (SeqFrom m)) :
    IsEquiboundedOnCompact Ω ↔ ∀ k : Set.Ici m, ∃ M : ℝ, ∀ u ∈ Ω, |u k| ≤ M := by
  rw [isEquiboundedOnCompact_iff]
  constructor
  · intro h k
    obtain ⟨M, hM⟩ := h {k} isCompact_singleton
    exact ⟨M, fun u hu ↦ hM u hu k rfl⟩
  · intro h K hK
    have hKfin : K.Finite := hK.finite_of_discrete
    choose M hM using h
    refine ⟨∑ k ∈ hKfin.toFinset, max (M k) 0, fun u hu k hk ↦ ?_⟩
    have hmem : k ∈ hKfin.toFinset := hKfin.mem_toFinset.mpr hk
    have hle : |u k| ≤ max (M k) 0 := (hM k u hu).trans (le_max_left _ _)
    have hsum : max (M k) 0 ≤ ∑ j ∈ hKfin.toFinset, max (M j) 0 :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0) hmem
    exact hle.trans hsum

/-- A subset `Ω ⊆ SeqFrom m` is equibounded on compact subsets of `ℤ_m` if and only if it is
von Neumann bounded in the locally convex space `SeqFrom m`. -/
theorem isEquiboundedOnCompact_iff_isVonNBounded {m : ℕ} (Ω : Set (SeqFrom m)) :
    IsEquiboundedOnCompact Ω ↔ Bornology.IsVonNBounded ℝ Ω := by
  rw [isEquiboundedOnCompact_iff_forall_coord_bounded, Bornology.isVonNBounded_pi_iff]
  refine forall_congr' fun k ↦ ?_
  rw [NormedSpace.isVonNBounded_iff']
  simp only [Set.forall_mem_image, Function.eval, Real.norm_eq_abs]

/-- Monotonicity of `IsEquiboundedOnCompact` under subset inclusion. -/
theorem IsEquiboundedOnCompact.mono {m : ℕ} {Ω₁ Ω₂ : Set (SeqFrom m)}
    (hsub : Ω₁ ⊆ Ω₂) (hΩ₂ : IsEquiboundedOnCompact Ω₂) : IsEquiboundedOnCompact Ω₁ :=
  fun K hK ↦ let ⟨M, hM⟩ := hΩ₂ K hK; ⟨M, fun u hu ↦ hM u (hsub hu)⟩

/-- Relative compactness in `SeqFrom m` (discrete Arzelà–Ascoli / Tychonoff): every
equibounded-on-compact subset `Ω ⊆ SeqFrom m` has compact closure. -/
theorem IsEquiboundedOnCompact.isCompact_closure {m : ℕ} {Ω : Set (SeqFrom m)}
    (hΩ : IsEquiboundedOnCompact Ω) : IsCompact (closure Ω) := by
  rw [isEquiboundedOnCompact_iff_forall_coord_bounded] at hΩ
  choose M hM using hΩ
  let B : Set (SeqFrom m) := Set.univ.pi fun k ↦ Set.Icc (-|M k|) |M k|
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_closed : IsClosed B := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hsub : Ω ⊆ B := fun u hu k _ ↦ abs_le.mp ((hM k u hu).trans (le_abs_self (M k)))
  exact hB_cpt.of_isClosed_subset isClosed_closure (closure_minimal hsub hB_closed)

/-- Any closed, equibounded-on-compact subset of `SeqFrom m` is compact. -/
theorem IsEquiboundedOnCompact.isCompact_of_isClosed {m : ℕ} {Ω : Set (SeqFrom m)}
    (hΩ : IsEquiboundedOnCompact Ω) (hclosed : IsClosed Ω) : IsCompact Ω := by
  rw [← hclosed.closure_eq]
  exact hΩ.isCompact_closure

/-- Every compact subset of `SeqFrom m` is equibounded on compact subsets of `ℤ_m`. -/
theorem isEquiboundedOnCompact_of_isCompact {m : ℕ} {Ω : Set (SeqFrom m)} (hΩ : IsCompact Ω) :
    IsEquiboundedOnCompact Ω := by
  rw [isEquiboundedOnCompact_iff_forall_coord_bounded]
  intro k
  obtain ⟨M, hM⟩ := (hΩ.image (continuous_apply k)).isBounded.exists_norm_le
  exact ⟨M, fun u hu ↦ by simpa [Real.norm_eq_abs] using hM (u k) ⟨u, hu, rfl⟩⟩

/-- Closure preserves `IsEquiboundedOnCompact`. -/
theorem IsEquiboundedOnCompact.closure {m : ℕ} {Ω : Set (SeqFrom m)}
    (hΩ : IsEquiboundedOnCompact Ω) : IsEquiboundedOnCompact (closure Ω) :=
  isEquiboundedOnCompact_of_isCompact hΩ.isCompact_closure

/-- Boundedness of `Ω^Δ`: if `Ω ⊆ SeqFrom m` is bounded, then its forward-difference image
`seqFwdDiff '' Ω` is also bounded. -/
theorem IsEquiboundedOnCompact.image_seqFwdDiff {m : ℕ} {Ω : Set (SeqFrom m)}
    (hΩ : IsEquiboundedOnCompact Ω) : IsEquiboundedOnCompact (seqFwdDiff '' Ω) := by
  rw [isEquiboundedOnCompact_iff_forall_coord_bounded] at hΩ ⊢
  intro k
  obtain ⟨M₁, hM₁⟩ := hΩ ⟨k.1 + 1, Nat.le_succ_of_le k.2⟩
  obtain ⟨M₂, hM₂⟩ := hΩ k
  refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [seqFwdDiff_apply]
  exact (abs_sub _ _).trans (add_le_add (hM₁ u hu) (hM₂ u hu))

/-! ### 3. Theorem 3: Schauder Linearization Fixed-Point Theorem -/

/-- Continuity of a map `Set.Ici m × SeqFrom m → ℝ` is equivalent to continuity in the sequence
argument for each fixed index `n : Set.Ici m`. -/
theorem continuous_uncurry_iff_forall_continuous {m : ℕ} (g : Set.Ici m → SeqFrom m → ℝ) :
    Continuous (fun p : Set.Ici m × SeqFrom m ↦ g p.1 p.2) ↔ ∀ n : Set.Ici m, Continuous (g n) :=
  continuous_prod_of_discrete_left

/-- Continuity of a map `Set.Ici m × SeqFrom m × SeqFrom m → ℝ` is equivalent to continuity in
`(y, u) : SeqFrom m × SeqFrom m` for each fixed index `n : Set.Ici m`. -/
theorem continuous_uncurry₂_iff_forall_continuous {m : ℕ}
    (G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ) :
    Continuous (fun p : Set.Ici m × SeqFrom m × SeqFrom m ↦ G p.1 p.2.1 p.2.2) ↔
      ∀ n : Set.Ici m, Continuous (fun p : SeqFrom m × SeqFrom m ↦ G n p.1 p.2) :=
  continuous_prod_of_discrete_left

/-- Continuity of `g : Set.Ici m → SeqFrom m → ℝ` follows from continuity of
`G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ` when `G k q q = g k q` for all `k, q`. -/
theorem continuous_uncurry_diag_of_continuous {m : ℕ} {g : Set.Ici m → SeqFrom m → ℝ}
    {G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ}
    (hG : Continuous (fun p : Set.Ici m × SeqFrom m × SeqFrom m ↦ G p.1 p.2.1 p.2.2))
    (hGg : ∀ k q, G k q q = g k q) :
    Continuous (fun p : Set.Ici m × SeqFrom m ↦ g p.1 p.2) := by
  have heq : (fun p : Set.Ici m × SeqFrom m ↦ g p.1 p.2) = fun p ↦ G p.1 p.2 p.2 := by
    ext p
    exact (hGg p.1 p.2).symm
  rw [heq]
  exact hG.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))

/-- Solution predicate for the functional boundary value problem Eq. (15) on `SeqFrom m`:
`Δ (a_n Δ x_n J(Δ x_n)) = g(n, x)` for all `n ∈ ℤ_m` and `x ∈ S`. -/
def IsFuncBVPSol {m : ℕ} (a : Set.Ici m → ℝ) (J : ℝ → ℝ)
    (g : Set.Ici m → SeqFrom m → ℝ) (S : Set (SeqFrom m)) (x : SeqFrom m) : Prop :=
  (∀ n : Set.Ici m,
    seqFwdDiff (fun k ↦ a k * seqFwdDiff x k * J (seqFwdDiff x k)) n = g n x) ∧ x ∈ S

/-- Definitional unfolding of `IsFuncBVPSol`. -/
theorem isFuncBVPSol_def {m : ℕ} (a : Set.Ici m → ℝ) (J : ℝ → ℝ)
    (g : Set.Ici m → SeqFrom m → ℝ) (S : Set (SeqFrom m)) (x : SeqFrom m) :
    IsFuncBVPSol a J g S x ↔
      (∀ n : Set.Ici m,
        seqFwdDiff (fun k ↦ a k * seqFwdDiff x k * J (seqFwdDiff x k)) n = g n x) ∧ x ∈ S :=
  Iff.rfl

/-- Characterization of `IsFuncBVPSol`. -/
@[simp, grind =]
theorem isFuncBVPSol_iff {m : ℕ} (a : Set.Ici m → ℝ) (J : ℝ → ℝ)
    (g : Set.Ici m → SeqFrom m → ℝ) (S : Set (SeqFrom m)) (x : SeqFrom m) :
    IsFuncBVPSol a J g S x ↔
      (∀ n : Set.Ici m,
        seqFwdDiff (fun k ↦ a k * seqFwdDiff x k * J (seqFwdDiff x k)) n = g n x) ∧ x ∈ S :=
  Iff.rfl

/-- Solution predicate for the linearized functional boundary value problem Eq. (16) on
`SeqFrom m` at parameter `u`: `Δ (a_n J(Δ u_n) Δ y_n) = G(n, y, u)` for all `n ∈ ℤ_m` and
`y ∈ S`. -/
def IsLinFuncBVPSol {m : ℕ} (a : Set.Ici m → ℝ) (J : ℝ → ℝ)
    (G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ) (S : Set (SeqFrom m))
    (u y : SeqFrom m) : Prop :=
  (∀ n : Set.Ici m,
    seqFwdDiff (fun k ↦ a k * J (seqFwdDiff u k) * seqFwdDiff y k) n = G n y u) ∧ y ∈ S

/-- Definitional unfolding of `IsLinFuncBVPSol`. -/
theorem isLinFuncBVPSol_def {m : ℕ} (a : Set.Ici m → ℝ) (J : ℝ → ℝ)
    (G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ) (S : Set (SeqFrom m))
    (u y : SeqFrom m) :
    IsLinFuncBVPSol a J G S u y ↔
      (∀ n : Set.Ici m,
        seqFwdDiff (fun k ↦ a k * J (seqFwdDiff u k) * seqFwdDiff y k) n = G n y u) ∧ y ∈ S :=
  Iff.rfl

/-- Characterization of `IsLinFuncBVPSol`. -/
@[simp, grind =]
theorem isLinFuncBVPSol_iff {m : ℕ} (a : Set.Ici m → ℝ) (J : ℝ → ℝ)
    (G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ) (S : Set (SeqFrom m))
    (u y : SeqFrom m) :
    IsLinFuncBVPSol a J G S u y ↔
      (∀ n : Set.Ici m,
        seqFwdDiff (fun k ↦ a k * J (seqFwdDiff u k) * seqFwdDiff y k) n = G n y u) ∧ y ∈ S :=
  Iff.rfl

/-- Diagonal equivalence between the linearized BVP at `(x, x)` and the nonlinear functional BVP
when `G k q q = g k q`. -/
theorem isLinFuncBVPSol_self_iff {m : ℕ} {a : Set.Ici m → ℝ} {J : ℝ → ℝ}
    {g : Set.Ici m → SeqFrom m → ℝ} {G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ}
    {S : Set (SeqFrom m)} {x : SeqFrom m} (hGg : ∀ k q, G k q q = g k q) :
    IsLinFuncBVPSol a J G S x x ↔ IsFuncBVPSol a J g S x := by
  simp only [isLinFuncBVPSol_iff, isFuncBVPSol_iff, hGg]
  constructor <;> rintro ⟨heq, hx⟩ <;> refine ⟨fun n ↦ ?_, hx⟩
  · have hn := heq n
    simp only [seqFwdDiff_apply] at hn ⊢
    linear_combination hn
  · have hn := heq n
    simp only [seqFwdDiff_apply] at hn ⊢
    linear_combination hn

/-- Theorem 3 in explicit operator form: if `Ω ⊆ SeqFrom m` is nonempty, closed,
convex, and equibounded on compact subsets of `ℤ_m`, `J` and `G` are continuous with
`G k q q = g k q`, and `T : SeqFrom m → SeqFrom m` maps each `u ∈ Ω` to the unique solution of
`IsLinFuncBVPSol a J G S u` with `T '' Ω ⊆ Ω` and `closure (T '' Ω) ⊆ S`, then `T` admits a fixed
point `x ∈ Ω` solving the functional BVP `IsFuncBVPSol a J g S x`.
(Continuity of `g` holds automatically from `hG` and `hGg`.) -/
theorem exists_isFuncBVPSol_of_operator {m : ℕ} {a : Set.Ici m → ℝ} {J : ℝ → ℝ}
    {g : Set.Ici m → SeqFrom m → ℝ} {G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ}
    {S Ω : Set (SeqFrom m)} {T : SeqFrom m → SeqFrom m}
    (hJ : Continuous J)
    (hG : Continuous (fun p : Set.Ici m × SeqFrom m × SeqFrom m ↦ G p.1 p.2.1 p.2.2))
    (hGg : ∀ k q, G k q q = g k q)
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : IsEquiboundedOnCompact Ω)
    (hT_unique : ∀ u ∈ Ω, ∀ y, IsLinFuncBVPSol a J G S u y ↔ y = T u)
    (hT_maps : T '' Ω ⊆ Ω)
    (hT_clos : closure (T '' Ω) ⊆ S) :
    ∃ x ∈ Ω, T x = x ∧ IsFuncBVPSol a J g S x := by
  have hΩ_compact : IsCompact Ω := hΩ_bdd.isCompact_of_isClosed hΩ_closed
  let K : Set (SeqFrom m) := closure (T '' Ω)
  have hK_sub_Ω : K ⊆ Ω := closure_minimal hT_maps hΩ_closed
  have hK_compact : IsCompact K := hΩ_compact.of_isClosed_subset isClosed_closure hK_sub_Ω
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let f : Ω → K := fun u ↦ ⟨T u.1, subset_closure (Set.mem_image_of_mem T u.2)⟩
  have hG_n : ∀ n : Set.Ici m, Continuous (fun p : SeqFrom m × SeqFrom m ↦ G n p.1 p.2) :=
    (continuous_uncurry₂_iff_forall_continuous G).mp hG
  have hgraph_eq : (f.graph : Set (Ω × K)) =
      ⋂ n : Set.Ici m, {p : Ω × K |
        seqFwdDiff (fun k ↦ a k * J (seqFwdDiff p.1.1 k) * seqFwdDiff p.2.1 k) n =
          G n p.2.1 p.1.1} := by
    ext ⟨u, v⟩
    simp only [Set.mem_iInter]
    change f u = v ↔ _
    rw [Subtype.ext_iff, eq_comm, ← hT_unique u.1 u.2 v.1, isLinFuncBVPSol_iff]
    exact ⟨fun ⟨heq, _⟩ ↦ heq, fun heq ↦ ⟨heq, hT_clos v.2⟩⟩
  have hf_graph_closed : IsClosed (f.graph : Set (Ω × K)) := by
    rw [hgraph_eq]
    refine isClosed_iInter fun n ↦ ?_
    have hp1 : Continuous (fun p : Ω × K ↦ p.1.1) := continuous_subtype_val.comp continuous_fst
    have hp2 : Continuous (fun p : Ω × K ↦ p.2.1) := continuous_subtype_val.comp continuous_snd
    have hterm : ∀ k : Set.Ici m, Continuous (fun p : Ω × K ↦
        a k * J (seqFwdDiff p.1.1 k) * seqFwdDiff p.2.1 k) := fun k ↦
      ((continuous_const.mul (hJ.comp ((continuous_seqFwdDiff_apply k).comp hp1))).mul
        ((continuous_seqFwdDiff_apply k).comp hp2))
    have hlhs : Continuous (fun p : Ω × K ↦
        seqFwdDiff (fun k ↦ a k * J (seqFwdDiff p.1.1 k) * seqFwdDiff p.2.1 k) n) := by
      have heq : (fun p : Ω × K ↦
          seqFwdDiff (fun k ↦ a k * J (seqFwdDiff p.1.1 k) * seqFwdDiff p.2.1 k) n) =
          fun p ↦ (a ⟨n.1 + 1, Nat.le_succ_of_le n.2⟩ *
            J (seqFwdDiff p.1.1 ⟨n.1 + 1, Nat.le_succ_of_le n.2⟩) *
            seqFwdDiff p.2.1 ⟨n.1 + 1, Nat.le_succ_of_le n.2⟩) -
            (a n * J (seqFwdDiff p.1.1 n) * seqFwdDiff p.2.1 n) :=
        funext fun p ↦ seqFwdDiff_apply _ n
      rw [heq]
      exact (hterm ⟨n.1 + 1, Nat.le_succ_of_le n.2⟩).sub (hterm n)
    have hrhs : Continuous (fun p : Ω × K ↦ G n p.2.1 p.1.1) :=
      (hG_n n).comp (hp2.prodMk hp1)
    exact isClosed_eq hlhs hrhs
  have hf_cont : Continuous f := continuous_of_isClosed_graph hf_graph_closed
  have hT_cont : ContinuousOn T Ω :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hf_cont)
  have hT_maps' : Set.MapsTo T Ω Ω := fun _ hu ↦ hT_maps (Set.mem_image_of_mem T hu)
  obtain ⟨x, hxΩ, hxFix⟩ :=
    exists_isFixedPt_of_locallyConvexSpace hΩ_ne hΩ_compact hΩ_conv hT_cont hT_maps'
  have hxSol : IsFuncBVPSol a J g S x :=
    (isLinFuncBVPSol_self_iff hGg).mp ((hT_unique x hxΩ x).mpr hxFix.symm)
  exact ⟨x, hxΩ, hxFix, hxSol⟩

/-- Theorem 3 in pure existential-uniqueness form: if `Ω ⊆ SeqFrom m` is
nonempty, closed, convex, and equibounded on compact subsets of `ℤ_m`, `J` and `G` are continuous
with `G k q q = g k q`, every `u ∈ Ω` admits a unique solution of `IsLinFuncBVPSol a J G S u`,
all such solutions lie in `Ω`, and the closure of the set of all such solutions lies in `S`, then
the functional BVP `IsFuncBVPSol a J g S` admits at least one solution `x ∈ Ω`.
(Continuity of `g` holds automatically from `hG` and `hGg`.) -/
theorem exists_isFuncBVPSol_of_linearization {m : ℕ} {a : Set.Ici m → ℝ} {J : ℝ → ℝ}
    {g : Set.Ici m → SeqFrom m → ℝ} {G : Set.Ici m → SeqFrom m → SeqFrom m → ℝ}
    {S Ω : Set (SeqFrom m)}
    (hJ : Continuous J)
    (hG : Continuous (fun p : Set.Ici m × SeqFrom m × SeqFrom m ↦ G p.1 p.2.1 p.2.2))
    (hGg : ∀ k q, G k q q = g k q)
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : IsEquiboundedOnCompact Ω)
    (hu : ∀ u ∈ Ω, ∃! y, IsLinFuncBVPSol a J G S u y)
    (hmaps : ∀ u ∈ Ω, ∀ y, IsLinFuncBVPSol a J G S u y → y ∈ Ω)
    (hclos : closure {y | ∃ u ∈ Ω, IsLinFuncBVPSol a J G S u y} ⊆ S) :
    ∃ x ∈ Ω, IsFuncBVPSol a J g S x := by
  classical
  let T : SeqFrom m → SeqFrom m := fun u ↦
    if h : u ∈ Ω then Classical.choose (hu u h).exists else 0
  have hT_sol : ∀ u ∈ Ω, IsLinFuncBVPSol a J G S u (T u) := fun u h ↦ by
    dsimp only [T]
    rw [dite_eq_left h]
    exact Classical.choose_spec (hu u h).exists
  have hT_unique : ∀ u ∈ Ω, ∀ y, IsLinFuncBVPSol a J G S u y ↔ y = T u := fun u h y ↦
    ⟨fun hy ↦ (hu u h).unique hy (hT_sol u h), fun hy ↦ hy ▸ hT_sol u h⟩
  have hT_img : T '' Ω = {y | ∃ u ∈ Ω, IsLinFuncBVPSol a J G S u y} := by
    ext y
    constructor
    · rintro ⟨u, huΩ, rfl⟩
      exact ⟨u, huΩ, hT_sol u huΩ⟩
    · rintro ⟨u, huΩ, hy⟩
      exact ⟨u, huΩ, ((hT_unique u huΩ y).mp hy).symm⟩
  have hT_maps : T '' Ω ⊆ Ω := by
    rintro _ ⟨u, huΩ, rfl⟩
    exact hmaps u huΩ (T u) (hT_sol u huΩ)
  have hT_clos : closure (T '' Ω) ⊆ S := by
    rw [hT_img]
    exact hclos
  obtain ⟨x, hxΩ, _, hxSol⟩ :=
    exists_isFuncBVPSol_of_operator hJ hG hGg hΩ_ne hΩ_closed hΩ_conv hΩ_bdd hT_unique hT_maps
      hT_clos
  exact ⟨x, hxΩ, hxSol⟩

/-- Bridge wrapper of Theorem 3 producing a sequence `x : ℕ → ℝ` (zero below `m`)
solving `Δ (a_n Δ x_n J(Δ x_n)) = g(n, x)` for all `n ≥ m`, with `restrictFrom m x ∈ Ω ∩ S`. -/
theorem exists_nat_bvp_of_linearization {m : ℕ} {a : ℕ → ℝ} {J : ℝ → ℝ}
    {g : ℕ → (ℕ → ℝ) → ℝ} {G : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    {S Ω : Set (SeqFrom m)}
    (hJ : Continuous J)
    (hG : ∀ n ≥ m, Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ G n p.1 p.2))
    (hGg : ∀ k ≥ m, ∀ q : ℕ → ℝ, G k q q = g k q)
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : IsEquiboundedOnCompact Ω)
    (hu : ∀ u ∈ Ω, ∃! y : SeqFrom m,
      (∀ n ≥ m, fwdDiff (fun k ↦ a k * J (fwdDiff (extendZeroFrom m u) k) *
        fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) ∧
      y ∈ S)
    (hmaps : ∀ u ∈ Ω, ∀ y : SeqFrom m,
      ((∀ n ≥ m, fwdDiff (fun k ↦ a k * J (fwdDiff (extendZeroFrom m u) k) *
        fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) ∧
      y ∈ S) → y ∈ Ω)
    (hclos : closure {y : SeqFrom m | ∃ u ∈ Ω,
      (∀ n ≥ m, fwdDiff (fun k ↦ a k * J (fwdDiff (extendZeroFrom m u) k) *
        fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) ∧
      y ∈ S} ⊆ S) :
    ∃ x : ℕ → ℝ, restrictFrom m x ∈ Ω ∧ restrictFrom m x ∈ S ∧ (∀ k < m, x k = 0) ∧
      ∀ n ≥ m, fwdDiff (fun k ↦ a k * fwdDiff x k * J (fwdDiff x k)) n = g n x := by
  let a' : Set.Ici m → ℝ := fun k ↦ a k.1
  let g' : Set.Ici m → SeqFrom m → ℝ := fun k q ↦ g k.1 (extendZeroFrom m q)
  let G' : Set.Ici m → SeqFrom m → SeqFrom m → ℝ :=
    fun k y u ↦ G k.1 (extendZeroFrom m y) (extendZeroFrom m u)
  have hG' : Continuous (fun p : Set.Ici m × SeqFrom m × SeqFrom m ↦ G' p.1 p.2.1 p.2.2) :=
    (continuous_uncurry₂_iff_forall_continuous G').mpr fun n ↦
      (hG n.1 n.2).comp ((continuous_extendZeroFrom m).prodMap (continuous_extendZeroFrom m))
  have hGg' : ∀ k q, G' k q q = g' k q := fun k q ↦ hGg k.1 k.2 (extendZeroFrom m q)
  have hlin_iff : ∀ u y : SeqFrom m,
      IsLinFuncBVPSol a' J G' S u y ↔
        (∀ n ≥ m, fwdDiff (fun k ↦ a k * J (fwdDiff (extendZeroFrom m u) k) *
          fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) ∧
        y ∈ S := by
    intro u y
    rw [isLinFuncBVPSol_iff]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h n hn
      have hstep := h ⟨n, hn⟩
      rwa [seqFwdDiff_linWeight_eq_fwdDiff a J u y ⟨n, hn⟩] at hstep
    · intro h n
      rw [seqFwdDiff_linWeight_eq_fwdDiff a J u y n]
      exact h n.1 n.2
  have hu' : ∀ u ∈ Ω, ∃! y, IsLinFuncBVPSol a' J G' S u y := by
    intro u huΩ
    obtain ⟨y, hy, huniq⟩ := hu u huΩ
    exact ⟨y, (hlin_iff u y).mpr hy, fun y' hy' ↦ huniq y' ((hlin_iff u y').mp hy')⟩
  have hmaps' : ∀ u ∈ Ω, ∀ y, IsLinFuncBVPSol a' J G' S u y → y ∈ Ω :=
    fun u huΩ y hy ↦ hmaps u huΩ y ((hlin_iff u y).mp hy)
  have hclos' : closure {y | ∃ u ∈ Ω, IsLinFuncBVPSol a' J G' S u y} ⊆ S := by
    have heq : {y | ∃ u ∈ Ω, IsLinFuncBVPSol a' J G' S u y} =
        {y : SeqFrom m | ∃ u ∈ Ω,
          (∀ n ≥ m, fwdDiff (fun k ↦ a k * J (fwdDiff (extendZeroFrom m u) k) *
            fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) ∧
          y ∈ S} := by
      ext y
      simp only [Set.mem_ofPred_eq, hlin_iff]
    rw [heq]
    exact hclos
  obtain ⟨x₀, hx₀Ω, hx₀Sol⟩ :=
    exists_isFuncBVPSol_of_linearization hJ hG' hGg' hΩ_ne hΩ_closed hΩ_conv hΩ_bdd hu' hmaps'
      hclos'
  rw [isFuncBVPSol_iff] at hx₀Sol
  refine ⟨extendZeroFrom m x₀, ?_, ?_, ?_, ?_⟩
  · simpa only [restrictFrom_extendZeroFrom] using hx₀Ω
  · simpa only [restrictFrom_extendZeroFrom] using hx₀Sol.2
  · intro k hk
    exact extendZeroFrom_of_lt x₀ hk
  · intro n hn
    have hstep := hx₀Sol.1 ⟨n, hn⟩
    have hnl := seqFwdDiff_comp_eq_fwdDiff
      (h := fun k : Set.Ici m ↦ a' k * seqFwdDiff x₀ k * J (seqFwdDiff x₀ k))
      (f := fun k ↦ a k * fwdDiff (extendZeroFrom m x₀) k *
        J (fwdDiff (extendZeroFrom m x₀) k))
      (fun k ↦ by dsimp only [a']; rw [seqFwdDiff_eq_fwdDiff_extendZeroFrom]) ⟨n, hn⟩
    rw [← hnl]
    exact hstep

end Papers.arxiv_2011_12048

end
