module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Abuin, Alejandro Anderson, Antonio
   Ferramosca, Esteban A. Hernandez-Vargas, Alejandro H. Gonzalez, "Dynamical Characterization
   of Antiviral Effects in COVID-19", arXiv:2012.15585 (v1), https://arxiv.org/abs/2012.15585.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2012_15585.Model

/-!
# Equilibrium Characterization, Asymptotic Stability, and Final-State Formula

Formalizes Section 3.1 and Property 1 of
Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez (`arXiv:2012.15585v1`) under standard Lean
axioms for the untreated target-cell-limited within-host viral dynamics model on
`EuclideanSpace ℝ (Fin 3)`:

1. Partition of the healthy equilibrium set $\mathcal{X}_s = \{x \in \mathbb{X} : I = 0, V = 0\}$
   into the subcritical equilibrium set $\mathcal{X}_s^1 = \{x \in \mathcal{X}_s : U < U_c\}$
   and the supercritical equilibrium set $\mathcal{X}_s^2 = \{x \in \mathcal{X}_s : U_c \le U\}$.
2. Global convergence along every untreated trajectory in $\mathbb{X}$: $U(t) \to U_\infty$,
   $I(t) \to 0$, and $V(t) \to 0$, with $0 < U_\infty < U_c$ whenever $x_0 \in \mathcal{X}$ and
   $(U_\infty, 0, 0) \in \mathcal{X}_s^1$ for every non-equilibrium initial state
   $x_0 \in \mathbb{X} \setminus \mathcal{X}_s$.
3. Closed-form Lambert $W$ formula for $U_\infty$ with the corrected additive sign in
   $K_0 = (\beta / c)((p / \delta) I_0 + V_0)$ and $-W_0(-R_0 e^{-(R_0 + K_0)}) \in (0, 1)$.
4. Lyapunov stability of every equilibrium in $\mathcal{X}_s^1$, approachability of every point in
   $\mathcal{X}_s^1$ (minimality of the asymptotically stable equilibrium set and non-attractiveness
   of singletons), and Lyapunov instability of every supercritical equilibrium $(U_s, 0, 0)$ with
   $U_s > U_c$.
5. Monotonicity and limit behavior of $U_\infty(U_0, I_0, V_0)$ as $U_0 \to 0^+$, $U_0 \to +\infty$,
   $(U_0, V_0) \to (U_c, 0)$, on $(0, U_c]$, and on $[U_c, \infty)$.

## Main declarations

* `Papers.arxiv_2012_15585.equilSet`, `Papers.arxiv_2012_15585.stableEquilSet`,
  `Papers.arxiv_2012_15585.unstableEquilSet`: equilibrium set partition `\eqref{eq:equilset}`,
  `\eqref{ec:setXs1}`, `\eqref{ec:setXs2}`.
* `Papers.arxiv_2012_15585.IsUntreatedSol.tendsto_targetCells`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.tendsto_infectedCells_zero`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.tendsto_virusLoad_zero`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.exists_tendsto_stableEquilSet`: global convergence in
  `X` and `𝒳`.
* `Papers.arxiv_2012_15585.initialConstant`, `Papers.arxiv_2012_15585.finalTargetCells`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.tendsto_targetCells_eq_finalTargetCells`,
  `Papers.arxiv_2012_15585.IsUntreatedSol.tendsto_equil_finalTargetCells`: repaired
  `\eqref{eq:Uinf}`.
* `Papers.arxiv_2012_15585.lyapunovStable_stableEquilSet`,
  `Papers.arxiv_2012_15585.exists_mem_activeStateSetX_tendsto_mkState`,
  `Papers.arxiv_2012_15585.exists_tendsto_stableEquilSet_of_notMem_equilSet`,
  `Papers.arxiv_2012_15585.not_attractive_singleton_stableEquilSet`,
  `Papers.arxiv_2012_15585.not_stable_unstableEquilSet`: Theorem `\ref{theo:AS}`.
* `Papers.arxiv_2012_15585.tendsto_finalTargetCells_zero`,
  `Papers.arxiv_2012_15585.tendsto_finalTargetCells_atTop`,
  `Papers.arxiv_2012_15585.tendsto_finalTargetCells_joint_critical`,
  `Papers.arxiv_2012_15585.finalTargetCells_strictMonoOn_lt_critical`,
  `Papers.arxiv_2012_15585.finalTargetCells_strictAntiOn_gt_critical`: Property
  `\ref{prop:infcond}`.

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`, `\label{sec:equilset}` and
  `\label{prop:infcond}`):
  - `\eqref{eq:equilset}`, `\eqref{ec:setXs1}`, `\eqref{ec:setXs2}`:
    `Papers.arxiv_2012_15585.equilSet`, `Papers.arxiv_2012_15585.stableEquilSet`,
    `Papers.arxiv_2012_15585.unstableEquilSet`.
  - Theorem `\ref{theo:AS}`: `Papers.arxiv_2012_15585.lyapunovStable_stableEquilSet`,
    `Papers.arxiv_2012_15585.exists_mem_activeStateSetX_tendsto_mkState`,
    `Papers.arxiv_2012_15585.exists_tendsto_stableEquilSet_of_notMem_equilSet`,
    `Papers.arxiv_2012_15585.not_attractive_singleton_stableEquilSet`,
    `Papers.arxiv_2012_15585.not_stable_unstableEquilSet`.
  - `\eqref{eq:Uinf}` (repaired): `Papers.arxiv_2012_15585.initialConstant`,
    `Papers.arxiv_2012_15585.finalTargetCells`,
    `Papers.arxiv_2012_15585.IsUntreatedSol.tendsto_targetCells_eq_finalTargetCells`.
  - Property `\ref{prop:infcond}` (items (i), repaired (ii), (iii), (iv)):
    `Papers.arxiv_2012_15585.tendsto_finalTargetCells_zero`,
    `Papers.arxiv_2012_15585.tendsto_finalTargetCells_atTop`,
    `Papers.arxiv_2012_15585.tendsto_finalTargetCells_joint_critical`,
    `Papers.arxiv_2012_15585.finalTargetCells_strictMonoOn_lt_critical`,
    `Papers.arxiv_2012_15585.finalTargetCells_strictAntiOn_gt_critical`.

## Formalization Notes

* In `\eqref{eq:Uinf}` and its accompanying prose (`ms.tex` lines 399-402), $K_0$ is written with
  a minus sign `(p / δ) I₀ - V₀` and the Lambert-W bound as `W(-R₀ e^{-(R₀ + K₀)}) ∈ (0, 1)`;
  integration of the first integral yields `K₀ = (β / c)((p / δ) I₀ + V₀)` and
  `-W₀(-R₀ e^{-(R₀ + K₀)}) ∈ (0, 1)`.
* In Property `\ref{prop:infcond}` item (ii) (`ms.tex` line 417), for any fixed $V_0 > 0$,
  $\lim_{U_0 \to U_c} U_\infty(U_0, 0, V_0) = U_\infty(U_c, 0, V_0) < U_c$; convergence to
  $U_c$ holds jointly as $(U_0, V_0) \to (U_c, 0)$ in $(0, \infty) \times [0, \infty)$.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2012_15585

/-! ### Equilibrium Sets and Invariance -/

/-- Healthy equilibrium set `{(U, I, V) ∈ X | I = 0 ∧ V = 0}`. -/
def equilSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ stateSetX ∧ x 1 = 0 ∧ x 2 = 0}

/-- Definitional unfolding of `equilSet`. -/
theorem equilSet_def :
    equilSet = {x : EuclideanSpace ℝ (Fin 3) | x ∈ stateSetX ∧ x 1 = 0 ∧ x 2 = 0} := rfl

@[simp, grind =]
theorem mem_equilSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ equilSet ↔ 0 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [equilSet_def, Set.mem_ofPred_eq, mem_stateSetX_iff]
  exact ⟨fun ⟨⟨h0, _, _⟩, h1, h2⟩ ↦ ⟨h0, h1, h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1.symm.le, h2.symm.le⟩, h1, h2⟩⟩

/-- Every equilibrium in `equilSet` belongs to the nonnegative state constraint set `stateSetX`. -/
theorem equilSet_subset_stateSetX : equilSet ⊆ stateSetX := fun _ hx ↦ hx.1

/-- On `stateSetX`, `equilSet` is precisely the zero set of `targetCellField r`. -/
theorem mem_equilSet_iff_targetCellField_eq_zero (r : TargetCellRates)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ stateSetX) :
    x ∈ equilSet ↔ targetCellField r x = 0 := by
  rw [mem_equilSet_iff]
  have hx0 : 0 ≤ x 0 := (mem_stateSetX_iff.mp hx).1
  constructor
  · rintro ⟨_, h1, h2⟩
    refine state_ext_coords ?_ ?_ ?_ <;>
      simp [targetCellField_apply_zero, targetCellField_apply_one, targetCellField_apply_two,
        h1, h2]
  · intro hz
    have h0 : -(r.beta * x 0 * x 2) = 0 := by
      simpa [targetCellField_apply_zero] using congrArg (· 0) hz
    have h1 : r.beta * x 0 * x 2 - r.delta * x 1 = 0 := by
      simpa [targetCellField_apply_one] using congrArg (· 1) hz
    have h2 : r.p * x 1 - r.c * x 2 = 0 := by
      simpa [targetCellField_apply_two] using congrArg (· 2) hz
    have hx1 : x 1 = 0 :=
      (mul_eq_zero.mp (by linarith : r.delta * x 1 = 0)).resolve_left r.delta_pos.ne'
    rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h2
    exact ⟨hx0, hx1, (mul_eq_zero.mp h2).resolve_left r.c_pos.ne'⟩

/-- Every trajectory starting at an equilibrium `x₀ ∈ equilSet` stays constant at `x₀` for all
`t ≥ 0`. -/
theorem untreatedSol_eq_self_of_mem_equilSet (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ equilSet) {t : ℝ} (ht : 0 ≤ t) :
    untreatedSol r x₀ t = x₀ := by
  have hx_stat : IsUntreatedSol r x₀ (fun _ ↦ x₀) := by
    rw [isUntreatedSol_iff, ODE.isGlobalForwardODESol_iff]
    refine ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ ?_⟩
    rw [(mem_equilSet_iff_targetCellField_eq_zero r (equilSet_subset_stateSetX hx₀)).mp hx₀]
    exact hasDerivWithinAt_const s (Ici 0) x₀
  exact (hx_stat.eqOn_untreatedSol (equilSet_subset_stateSetX hx₀) ht).symm

/-- Subcritical asymptotically stable equilibrium subset
`{(U, I, V) ∈ equilSet | U < criticalTargetCells r}`. -/
def stableEquilSet (r : TargetCellRates) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ equilSet ∧ x 0 < criticalTargetCells r}

/-- Definitional unfolding of `stableEquilSet`. -/
theorem stableEquilSet_def (r : TargetCellRates) :
    stableEquilSet r =
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ equilSet ∧ x 0 < criticalTargetCells r} := rfl

@[simp, grind =]
theorem mem_stableEquilSet_iff {r : TargetCellRates} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ stableEquilSet r ↔ 0 ≤ x 0 ∧ x 0 < criticalTargetCells r ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [stableEquilSet_def, Set.mem_ofPred_eq, mem_equilSet_iff]
  exact ⟨fun ⟨⟨h0, h1, h2⟩, hlt⟩ ↦ ⟨h0, hlt, h1, h2⟩,
    fun ⟨h0, hlt, h1, h2⟩ ↦ ⟨⟨h0, h1, h2⟩, hlt⟩⟩

/-- Every subcritical equilibrium belongs to `equilSet`. -/
theorem stableEquilSet_subset_equilSet (r : TargetCellRates) : stableEquilSet r ⊆ equilSet :=
  fun _ hx ↦ hx.1

/-- Supercritical unstable equilibrium subset
`{(U, I, V) ∈ equilSet | criticalTargetCells r ≤ U}`. -/
def unstableEquilSet (r : TargetCellRates) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ equilSet ∧ criticalTargetCells r ≤ x 0}

/-- Definitional unfolding of `unstableEquilSet`. -/
theorem unstableEquilSet_def (r : TargetCellRates) :
    unstableEquilSet r =
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ equilSet ∧ criticalTargetCells r ≤ x 0} := rfl

@[simp, grind =]
theorem mem_unstableEquilSet_iff {r : TargetCellRates} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unstableEquilSet r ↔ criticalTargetCells r ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [unstableEquilSet_def, Set.mem_ofPred_eq, mem_equilSet_iff]
  exact ⟨fun ⟨⟨_, h1, h2⟩, hle⟩ ↦ ⟨hle, h1, h2⟩,
    fun ⟨hle, h1, h2⟩ ↦ ⟨⟨(criticalTargetCells_pos r).le.trans hle, h1, h2⟩, hle⟩⟩

/-- Every supercritical equilibrium belongs to `equilSet`. -/
theorem unstableEquilSet_subset_equilSet (r : TargetCellRates) :
    unstableEquilSet r ⊆ equilSet := fun _ hx ↦ hx.1

/-- `equilSet` is partitioned as the union of `stableEquilSet r` and `unstableEquilSet r`. -/
theorem stableEquilSet_union_unstableEquilSet (r : TargetCellRates) :
    stableEquilSet r ∪ unstableEquilSet r = equilSet := by
  ext x
  simp only [Set.mem_union, mem_stableEquilSet_iff, mem_unstableEquilSet_iff, mem_equilSet_iff]
  constructor
  · rintro (⟨h0, _, h1, h2⟩ | ⟨hle, h1, h2⟩)
    · exact ⟨h0, h1, h2⟩
    · exact ⟨(criticalTargetCells_pos r).le.trans hle, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    rcases lt_or_ge (x 0) (criticalTargetCells r) with hlt | hge
    · exact Or.inl ⟨h0, hlt, h1, h2⟩
    · exact Or.inr ⟨hge, h1, h2⟩

/-- `stableEquilSet r` and `unstableEquilSet r` are disjoint. -/
theorem disjoint_stableEquilSet_unstableEquilSet (r : TargetCellRates) :
    Disjoint (stableEquilSet r) (unstableEquilSet r) := by
  refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
  rw [mem_stableEquilSet_iff] at h1; rw [mem_unstableEquilSet_iff] at h2
  linarith [h1.2.1, h2.1]

/-! ### Global Convergence of Untreated Solutions -/

private theorem tendsto_of_antitoneOn_bddBelow {f : ℝ → ℝ} {m : ℝ} (hf : AntitoneOn f (Ici 0))
    (hm : ∀ t ≥ 0, m ≤ f t) :
    ∃ l : ℝ, m ≤ l ∧ l ≤ f 0 ∧ (∀ t ≥ 0, l ≤ f t) ∧ Tendsto f atTop (𝓝 l) := by
  let S : Set ℝ := f '' Ici 0
  have hS_ne : S.Nonempty := ⟨f 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨m, fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hm t ht⟩
  let l : ℝ := sInf S
  have hl_le : ∀ t ≥ 0, l ≤ f t := fun t ht ↦ csInf_le hS_bdd ⟨t, ht, rfl⟩
  refine ⟨l, le_csInf hS_ne fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hm t ht, hl_le 0 le_rfl, hl_le,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hT_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right l hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hl_le t (hT.trans ht)], by linarith [hf hT (hT.trans ht) ht]⟩

private theorem tendsto_mkState_of_coords {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u i v : ℝ}
    (h0 : Tendsto (fun t ↦ x t 0) atTop (𝓝 u)) (h1 : Tendsto (fun t ↦ x t 1) atTop (𝓝 i))
    (h2 : Tendsto (fun t ↦ x t 2) atTop (𝓝 v)) : Tendsto x atTop (𝓝 (mkState u i v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsq : Tendsto (fun t ↦ dist (x t) (mkState u i v) ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun t ↦ (x t 0 - u) ^ 2 + (x t 1 - i) ^ 2 + (x t 2 - v) ^ 2)
        atTop (𝓝 0) := by
      simpa using (((h0.sub_const u).pow 2).add ((h1.sub_const i).pow 2)).add
        ((h2.sub_const v).pow 2)
    refine hsum.congr fun t ↦ ?_
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [mkState_apply_zero, mkState_apply_one, mkState_apply_two, add_assoc]
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun t ↦
    Real.sqrt_sq dist_nonneg

private theorem hasDerivWithinAt_infectPlusScaledVirus {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ x τ 1 + (r.delta / r.p) * x τ 2)
      (r.beta * (x t 0 - criticalTargetCells r) * x t 2) (Ici 0) t := by
  have hd := hx.hasDerivWithinAt_coords ht
  convert hd.2.1.add (hd.2.2.const_mul (r.delta / r.p)) using 1
  rw [criticalTargetCells_def]
  have hp := r.p_pos.ne'; have hβ := r.beta_pos.ne'
  field_simp [hp, hβ]; ring

private theorem infectPlusScaledVirus_continuousOn {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) :
    ContinuousOn (fun t ↦ x t 1 + (r.delta / r.p) * x t 2) (Ici 0) :=
  ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).add
    (continuousOn_const.mul
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn))

private theorem coord_dist_lt {x y : EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (h : dist x y < δ) (k : Fin 3) : |x k - y k| < δ := by
  simpa [Real.dist_eq] using (PiLp.dist_apply_le x y k).trans_lt h

private theorem norm_sub_lt_of_coords_lt {x y : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 < ε)
    (h0 : |x 0 - y 0| < ε / 2) (h1 : |x 1 - y 1| < ε / 2) (h2 : |x 2 - y 2| < ε / 2) :
    dist x y < ε := by
  have hsq : ‖x - y‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    nlinarith [abs_lt.mp h0, abs_lt.mp h1, abs_lt.mp h2, sq_nonneg ε]
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- Along any untreated solution starting in `stateSetX`, `U(t)` converges to a limit
`u_inf ∈ [0, x₀ 0]`. -/
theorem IsUntreatedSol.tendsto_targetCells {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) :
    ∃ u_inf ∈ Icc 0 (x₀ 0), Tendsto (fun t ↦ x t 0) atTop (𝓝 u_inf) := by
  obtain ⟨u_inf, hm, hle0, _, hlim⟩ := tendsto_of_antitoneOn_bddBelow
    (hx.antitone_targetCells hx₀) fun t ht ↦ (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)).1
  rw [hx.apply_zero] at hle0
  exact ⟨u_inf, ⟨hm, hle0⟩, hlim⟩

/-- Along any untreated solution starting in `stateSetX`, `I(t) → 0` as `t → +∞`. -/
theorem IsUntreatedSol.tendsto_infectedCells_zero {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) :
    Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
  let S : ℝ → ℝ := fun t ↦ x t 0 + x t 1
  have hS_cont : ContinuousOn S (Ici 0) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).add
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn)
  have hS_deriv : ∀ t ≥ 0, HasDerivWithinAt S (-r.delta * x t 1) (Ici t) t := fun t ht ↦ by
    have hd := hx.hasDerivWithinAt_coords ht
    convert (hd.1.add hd.2.1).mono (Ici_subset_Ici.mpr ht) using 1; ring
  have hS_anti : AntitoneOn S (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hS_cont
      (f' := fun t ↦ -r.delta * x t 1) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · have hd := hx.hasDerivWithinAt_coords (interior_subset ht)
      convert (hd.1.add hd.2.1).mono interior_subset using 1; ring
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.delta_pos.le)
        (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ (interior_subset ht))).2.1
  obtain ⟨L, _, _, _, hS_lim⟩ := tendsto_of_antitoneOn_bddBelow (m := 0) hS_anti fun t ht ↦
    add_nonneg (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)).1
      (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)).2.1
  let M : ℝ := max (x₀ 0 + x₀ 1) (max (x₀ 2) (r.p * (x₀ 0 + x₀ 1) / r.c))
  let B : ℝ := r.beta * M ^ 2 + r.delta * M
  have hderiv_bd : ∀ t ∈ Ici (0 : ℝ), ‖r.beta * x t 0 * x t 2 - r.delta * x t 1‖ ≤ B :=
    fun t ht ↦ by
      have hnn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)
      have hb := hx.bounds hx₀ ht
      have h0M : x t 0 ≤ M := (by linarith [hnn.2.1, hb.1] : x t 0 ≤ x₀ 0 + x₀ 1).trans
        (le_max_left _ _)
      have h1M : x t 1 ≤ M := (by linarith [hnn.1, hb.1] : x t 1 ≤ x₀ 0 + x₀ 1).trans
        (le_max_left _ _)
      have h2M : x t 2 ≤ M := hb.2.trans (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_le]
      have h12 : r.beta * x t 0 * x t 2 ≤ r.beta * M ^ 2 := by
        nlinarith [mul_nonneg r.beta_pos.le hnn.1, mul_nonneg r.beta_pos.le (hnn.1.trans h0M)]
      have h34 : r.delta * x t 1 ≤ r.delta * M := mul_le_mul_of_nonneg_left h1M r.delta_pos.le
      dsimp only [B]
      exact ⟨by nlinarith [mul_nonneg r.beta_pos.le hnn.1, r.delta_pos],
        by linarith [mul_nonneg r.delta_pos.le hnn.2.1]⟩
  have hI_lip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖x s 1 - x t 1‖ ≤ B * ‖s - t‖ :=
    fun s hs t ht ↦ (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hx.hasDerivWithinAt_coords hτ).2.1) hderiv_bd ht hs
  have huc : UniformContinuousOn (fun t ↦ -r.delta * x t 1) (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let B' : ℝ := max (r.delta * B) 1
    have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨ε / B', div_pos hε hB', fun s hs t ht hst ↦ ?_⟩
    have hmul_le : dist (-r.delta * x s 1) (-r.delta * x t 1) ≤ (r.delta * B) * dist s t := by
      rw [Real.dist_eq, Real.dist_eq, show -r.delta * x s 1 - -r.delta * x t 1 =
          -(r.delta * (x s 1 - x t 1)) by ring, abs_neg, abs_mul, abs_of_pos r.delta_pos,
        ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hI_lip s hs t ht) r.delta_pos.le).trans_eq (by ring)
    exact (hmul_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)).trans_lt
      ((mul_lt_mul_of_pos_left hst hB').trans_eq (mul_div_cancel₀ ε hB'.ne'))
  have hmul : Tendsto (fun t ↦ (-r.delta)⁻¹ * (-r.delta * x t 1)) atTop (𝓝 0) := by
    simpa using (ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      hS_cont hS_lim hS_deriv huc).const_mul (-r.delta)⁻¹
  refine hmul.congr fun t ↦ ?_
  have hδ := r.delta_pos.ne'
  field_simp [hδ]

/-- Along any untreated solution starting in `stateSetX`, `V(t) → 0` as `t → +∞`, proved via
`ODE.le_affine_exp_of_hasDerivWithinAt_le`. -/
theorem IsUntreatedSol.tendsto_virusLoad_zero {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) :
    Tendsto (fun t ↦ x t 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (hx.tendsto_infectedCells_zero hx₀)
    (r.c * ε / (2 * r.p)) (div_pos (mul_pos r.c_pos hε) (mul_pos zero_lt_two r.p_pos))
  let T : ℝ := max T₁ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hV_exp : ∀ t ≥ T,
      x t 2 ≤ x T 2 * Real.exp (-r.c * (t - T)) + (ε / 2) * (1 - Real.exp (-r.c * (t - T))) :=
    fun t ht ↦ by
      have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le (V := fun s ↦ x s 2)
        (V' := fun s ↦ r.p * x s 1 - r.c * x s 2) (c := r.c * ε / 2) r.c_pos
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
          (hx.continuousOn.mono (Ici_subset_Ici.mpr hT0)))
        (fun s hs ↦ ((hx.hasDerivWithinAt_coords (hT0.trans hs)).2.2).mono
          (Ici_subset_Ici.mpr (hT0.trans hs)))
        (fun s hs ↦ by
          have h1 := hT₁ s ((le_max_left T₁ 0).trans hs)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg
            (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ (hT0.trans hs))).2.1] at h1
          have hsimp : r.p * (r.c * ε / (2 * r.p)) = r.c * ε / 2 := by
            field_simp [r.p_pos.ne']
          linarith [mul_le_mul_of_nonneg_left h1.le r.p_pos.le]) ht
      have hdiv : (r.c * ε / 2) / r.c = ε / 2 := by field_simp [r.c_pos.ne']
      rwa [hdiv] at hgr
  have hexp_lim : Tendsto (fun t : ℝ ↦ x T 2 * Real.exp (-r.c * (t - T))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -r.c * (t - T)) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr r.c_pos)).comp
        (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (x T 2)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  refine ⟨max T T₂, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have h2nn : 0 ≤ x t 2 := (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ (hT0.trans htT))).2.2
  have hexp_lt : x T 2 * Real.exp (-r.c * (t - T)) < ε / 2 := by
    have h := hT₂ t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero] at h
    exact (abs_lt.mp h).2
  have h1_le : 1 - Real.exp (-r.c * (t - T)) ≤ 1 := by linarith [Real.exp_pos (-r.c * (t - T))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2nn]
  linarith [hV_exp t htT, mul_le_mul_of_nonneg_left h1_le (half_pos hε).le]

/-- Positivity of the asymptotic limit `u_inf` when starting in `stateSetX` with `0 < x₀ 0`. -/
theorem IsUntreatedSol.pos_of_tendsto_targetCells {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX) (hu₀ : 0 < x₀ 0)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {u_inf : ℝ} (hlim : Tendsto (fun t ↦ x t 0) atTop (𝓝 u_inf)) : 0 < u_inf := by
  let C₀ : ℝ :=
    x₀ 0 + x₀ 1 + (r.delta / r.p) * x₀ 2 - criticalTargetCells r * Real.log (x₀ 0)
  have hlow : ∀ t ≥ (0 : ℝ), Real.exp (-C₀ / criticalTargetCells r) ≤ x t 0 := fun t ht ↦ by
    have hfi := hx.firstIntegral_eq hu₀ ht
    have hnn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)
    have hnonneg : 0 ≤ x t 0 + x t 1 + (r.delta / r.p) * x t 2 :=
      add_nonneg (add_nonneg hnn.1 hnn.2.1)
        (mul_nonneg (div_pos r.delta_pos r.p_pos).le hnn.2.2)
    have hlog_ge : -C₀ / criticalTargetCells r ≤ Real.log (x t 0) := by
      rw [div_le_iff₀ (criticalTargetCells_pos r)]; linarith
    exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log (hx.targetCells_pos hu₀ ht))
  exact (Real.exp_pos _).trans_le (ge_of_tendsto hlim (eventually_atTop.mpr ⟨(0 : ℝ), hlow⟩))

/-- For every trajectory starting in `activeStateSetX`, the asymptotic target-cell limit satisfies
`u_inf < criticalTargetCells r`. -/
theorem IsUntreatedSol.lt_criticalTargetCells_of_tendsto_targetCells {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {u_inf : ℝ} (hlim : Tendsto (fun t ↦ x t 0) atTop (𝓝 u_inf)) :
    u_inf < criticalTargetCells r := by
  by_contra hnot
  push Not at hnot
  have hx₀X : x₀ ∈ stateSetX := activeStateSetX_subset_stateSetX hx₀
  have hu_ge : ∀ t ≥ (0 : ℝ), criticalTargetCells r ≤ x t 0 := fun t ht ↦ by
    have hanti := hx.antitone_targetCells hx₀X
    exact hnot.trans (le_of_tendsto hlim
      (eventually_atTop.mpr ⟨t, fun s hs ↦ hanti ht (ht.trans hs) hs⟩))
  let W : ℝ → ℝ := fun t ↦ x t 1 + (r.delta / r.p) * x t 2
  have hW_mono : MonotoneOn W (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (infectPlusScaledVirus_continuousOn hx)
      (f' := fun t ↦ r.beta * (x t 0 - criticalTargetCells r) * x t 2)
      (fun t ht ↦ (hasDerivWithinAt_infectPlusScaledVirus hx (interior_subset ht)).mono
        interior_subset)
      fun t ht ↦ mul_nonneg (mul_nonneg r.beta_pos.le
        (sub_nonneg.mpr (hu_ge t (interior_subset ht))))
        (hx.virusLoad_pos hx₀ (interior_subset ht)).le
  have hW0_pos : 0 < W 0 := by
    have hx₀_act := mem_activeStateSetX_iff.mp hx₀
    simp only [W, hx.apply_zero]
    exact add_pos_of_nonneg_of_pos hx₀_act.2.1 (mul_pos (div_pos r.delta_pos r.p_pos) hx₀_act.2.2)
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    simpa [W] using (hx.tendsto_infectedCells_zero hx₀X).add
      ((hx.tendsto_virusLoad_zero hx₀X).const_mul (r.delta / r.p))
  linarith [ge_of_tendsto hW_lim (eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ hW_mono le_rfl ht ht⟩)]

/-- Every untreated solution starting in `activeStateSetX` converges to an equilibrium
`mkState u_inf 0 0 ∈ stableEquilSet r` with `u_inf ∈ Ioo 0 (criticalTargetCells r)`. -/
theorem IsUntreatedSol.exists_tendsto_stableEquilSet {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) :
    ∃ u_inf ∈ Ioo 0 (criticalTargetCells r),
      mkState u_inf 0 0 ∈ stableEquilSet r ∧ Tendsto x atTop (𝓝 (mkState u_inf 0 0)) := by
  have hx₀X : x₀ ∈ stateSetX := activeStateSetX_subset_stateSetX hx₀
  obtain ⟨u_inf, _, hu_lim⟩ := hx.tendsto_targetCells hx₀X
  have hu_pos := hx.pos_of_tendsto_targetCells hx₀X (mem_activeStateSetX_iff.mp hx₀).1 hu_lim
  have hu_lt := hx.lt_criticalTargetCells_of_tendsto_targetCells hx₀ hu_lim
  refine ⟨u_inf, ⟨hu_pos, hu_lt⟩, ?_, tendsto_mkState_of_coords hu_lim
    (hx.tendsto_infectedCells_zero hx₀X) (hx.tendsto_virusLoad_zero hx₀X)⟩
  rw [mem_stableEquilSet_iff]
  exact ⟨hu_pos.le, hu_lt, rfl, rfl⟩

/-! ### Closed-Form Final Target-Cell Limit via Lambert W -/

/-- Initial-condition constant `K₀ = (β / c) * ((p / δ) * i₀ + v₀)` in the conserved first
integral. -/
noncomputable def initialConstant (r : TargetCellRates) (i₀ v₀ : ℝ) : ℝ :=
  (r.beta / r.c) * ((r.p / r.delta) * i₀ + v₀)

/-- Definitional unfolding of `initialConstant`. -/
theorem initialConstant_def (r : TargetCellRates) (i₀ v₀ : ℝ) :
    initialConstant r i₀ v₀ = (r.beta / r.c) * ((r.p / r.delta) * i₀ + v₀) := rfl

@[simp, grind =]
theorem initialConstant_zero_zero (r : TargetCellRates) : initialConstant r 0 0 = 0 := by
  simp [initialConstant_def]

/-- Nonnegativity of `initialConstant r i₀ v₀` when `0 ≤ i₀` and `0 ≤ v₀`. -/
theorem initialConstant_nonneg (r : TargetCellRates) {i₀ v₀ : ℝ}
    (hi₀ : 0 ≤ i₀) (hv₀ : 0 ≤ v₀) : 0 ≤ initialConstant r i₀ v₀ := by
  rw [initialConstant_def]
  exact mul_nonneg (div_pos r.beta_pos r.c_pos).le
    (add_nonneg (mul_nonneg (div_pos r.p_pos r.delta_pos).le hi₀) hv₀)

/-- Strict positivity of `initialConstant r i₀ v₀` when `0 ≤ i₀` and `0 < v₀`. -/
theorem initialConstant_pos (r : TargetCellRates) {i₀ v₀ : ℝ}
    (hi₀ : 0 ≤ i₀) (hv₀ : 0 < v₀) : 0 < initialConstant r i₀ v₀ := by
  rw [initialConstant_def]
  exact mul_pos (div_pos r.beta_pos r.c_pos)
    (add_pos_of_nonneg_of_pos (mul_nonneg (div_pos r.p_pos r.delta_pos).le hi₀) hv₀)

/-- Closed-form asymptotic target-cell limit
`U_∞(u₀, i₀, v₀) = -U_c * W₀(-R₀ * exp (-(R₀ + K₀)))`. -/
noncomputable def finalTargetCells (r : TargetCellRates) (u₀ i₀ v₀ : ℝ) : ℝ :=
  -(criticalTargetCells r) *
    Real.lambertW (-(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀))))

/-- Definitional unfolding of `finalTargetCells`. -/
theorem finalTargetCells_def (r : TargetCellRates) (u₀ i₀ v₀ : ℝ) :
    finalTargetCells r u₀ i₀ v₀ =
      -(criticalTargetCells r) *
        Real.lambertW
          (-(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)))) :=
  rfl

@[simp, grind =]
theorem finalTargetCells_zero_left (r : TargetCellRates) (i₀ v₀ : ℝ) :
    finalTargetCells r 0 i₀ v₀ = 0 := by
  simp [finalTargetCells_def, reprodNumber_def]

private theorem mul_exp_neg_lt_exp_neg_one {R : ℝ} (hR : R ≠ 1) :
    R * Real.exp (-R) < Real.exp (-1) := by
  have hadd : R < Real.exp (R - 1) := by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hR)]
  rw [sub_eq_add_neg, Real.exp_add] at hadd
  calc R * Real.exp (-R) < Real.exp R * Real.exp (-1) * Real.exp (-R) :=
        mul_lt_mul_of_pos_right hadd (Real.exp_pos _)
    _ = (Real.exp R * Real.exp (-R)) * Real.exp (-1) := by ring
    _ = Real.exp (-1) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private theorem mul_exp_neg_le_exp_neg_one (R : ℝ) : R * Real.exp (-R) ≤ Real.exp (-1) := by
  rcases eq_or_ne R 1 with rfl | hne
  · simp
  · exact (mul_exp_neg_lt_exp_neg_one hne).le

/-- The Lambert-`W` argument in `finalTargetCells` lies in `[-exp (-1), 0]` whenever
`u₀, i₀, v₀ ≥ 0`. -/
theorem neg_reprodNumber_mul_exp_mem_Icc (r : TargetCellRates) {u₀ i₀ v₀ : ℝ}
    (hu₀ : 0 ≤ u₀) (hi₀ : 0 ≤ i₀) (hv₀ : 0 ≤ v₀) :
    -(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀))) ∈
      Icc (-Real.exp (-1)) 0 := by
  have hR : 0 ≤ reprodNumber r u₀ := by
    rw [reprodNumber_eq_div_criticalTargetCells]
    exact div_nonneg hu₀ (criticalTargetCells_pos r).le
  have hexpK : Real.exp (-initialConstant r i₀ v₀) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (initialConstant_nonneg r hi₀ hv₀))
  refine ⟨?_, neg_nonpos.mpr (mul_nonneg hR (Real.exp_pos _).le)⟩
  rw [neg_le_neg_iff, show reprodNumber r u₀ *
      Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)) =
      (reprodNumber r u₀ * Real.exp (-reprodNumber r u₀)) *
        Real.exp (-initialConstant r i₀ v₀) by rw [neg_add, Real.exp_add, mul_assoc]]
  calc (reprodNumber r u₀ * Real.exp (-reprodNumber r u₀)) * Real.exp (-initialConstant r i₀ v₀)
      ≤ (reprodNumber r u₀ * Real.exp (-reprodNumber r u₀)) * 1 :=
        mul_le_mul_of_nonneg_left hexpK (mul_nonneg hR (Real.exp_pos _).le)
    _ ≤ Real.exp (-1) := by simpa using mul_exp_neg_le_exp_neg_one (reprodNumber r u₀)

/-- For `u₀ > 0`, `i₀ ≥ 0`, and `v₀ > 0`, `-W₀(-R₀ e^{-(R₀ + K₀)}) ∈ (0, 1)`. -/
theorem neg_lambertW_mem_Ioo (r : TargetCellRates) {u₀ i₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hi₀ : 0 ≤ i₀) (hv₀ : 0 < v₀) :
    -Real.lambertW
      (-(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)))) ∈
      Ioo 0 1 := by
  let z : ℝ := -(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)))
  have hz_mem := neg_reprodNumber_mul_exp_mem_Icc r hu₀.le hi₀ hv₀.le
  have hR_pos : 0 < reprodNumber r u₀ := by
    rw [reprodNumber_eq_div_criticalTargetCells]; exact div_pos hu₀ (criticalTargetCells_pos r)
  have hexpK_lt : Real.exp (-initialConstant r i₀ v₀) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (initialConstant_pos r hi₀ hv₀))
  have hz_gt : -Real.exp (-1) < z := by
    rw [show z = -((reprodNumber r u₀ * Real.exp (-reprodNumber r u₀)) *
        Real.exp (-initialConstant r i₀ v₀)) by simp only [z, neg_add, Real.exp_add, mul_assoc],
      neg_lt_neg_iff]
    exact (mul_lt_mul_of_pos_left hexpK_lt (mul_pos hR_pos (Real.exp_pos _))).trans_le
      (by simpa using mul_exp_neg_le_exp_neg_one (reprodNumber r u₀))
  have hW_neg : Real.lambertW z < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn hz_mem.1 (neg_nonpos.mpr (Real.exp_pos _).le)
      (neg_neg_of_pos (mul_pos hR_pos (Real.exp_pos _)))
  exact ⟨neg_pos.mpr hW_neg, by linarith [Real.lambertW_neg_one_lt hz_gt]⟩

/-- Positivity of `finalTargetCells r u₀ i₀ v₀` for `u₀ > 0`, `i₀ ≥ 0`, `v₀ ≥ 0`. -/
theorem finalTargetCells_pos (r : TargetCellRates) {u₀ i₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hi₀ : 0 ≤ i₀) (hv₀ : 0 ≤ v₀) : 0 < finalTargetCells r u₀ i₀ v₀ := by
  have hz_mem := neg_reprodNumber_mul_exp_mem_Icc r hu₀.le hi₀ hv₀
  have hR_pos : 0 < reprodNumber r u₀ := by
    rw [reprodNumber_eq_div_criticalTargetCells]; exact div_pos hu₀ (criticalTargetCells_pos r)
  have hW_neg : Real.lambertW
      (-(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)))) < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn hz_mem.1 (neg_nonpos.mpr (Real.exp_pos _).le)
      (neg_neg_of_pos (mul_pos hR_pos (Real.exp_pos _)))
  rw [finalTargetCells_def]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (criticalTargetCells_pos r)) hW_neg

private theorem finalTargetCells_lt_critical_of_pos_lt {r : TargetCellRates} {u₀ i₀ v₀ : ℝ}
    (hbd : 0 < reprodNumber r u₀ →
      (reprodNumber r u₀ * Real.exp (-reprodNumber r u₀)) * Real.exp (-initialConstant r i₀ v₀) <
        Real.exp (-1)) :
    finalTargetCells r u₀ i₀ v₀ < criticalTargetCells r := by
  have hgt : -Real.exp (-1) <
      -(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀))) := by
    rw [show -(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀))) =
        -((reprodNumber r u₀ * Real.exp (-reprodNumber r u₀)) *
          Real.exp (-initialConstant r i₀ v₀)) by rw [neg_add, Real.exp_add, mul_assoc],
      neg_lt_neg_iff]
    rcases le_or_gt (reprodNumber r u₀) 0 with hR | hR
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hR (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans_lt (Real.exp_pos (-1))
    · exact hbd hR
  rw [finalTargetCells_def]
  simpa using mul_lt_mul_of_neg_left (Real.lambertW_neg_one_lt hgt)
    (neg_lt_zero.mpr (criticalTargetCells_pos r))

/-- Strict subcriticality `finalTargetCells r u₀ i₀ v₀ < criticalTargetCells r` for `i₀ ≥ 0` and
`v₀ > 0` (regardless of `u₀ : ℝ`). -/
theorem finalTargetCells_lt_criticalTargetCells (r : TargetCellRates) (u₀ : ℝ) {i₀ v₀ : ℝ}
    (hi₀ : 0 ≤ i₀) (hv₀ : 0 < v₀) : finalTargetCells r u₀ i₀ v₀ < criticalTargetCells r := by
  refine finalTargetCells_lt_critical_of_pos_lt fun hR ↦ ?_
  have hexpK_lt : Real.exp (-initialConstant r i₀ v₀) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (initialConstant_pos r hi₀ hv₀))
  exact (mul_lt_mul_of_pos_left hexpK_lt (mul_pos hR (Real.exp_pos _))).trans_le
    (by simpa using mul_exp_neg_le_exp_neg_one (reprodNumber r u₀))

/-- Strict subcriticality `finalTargetCells r u₀ i₀ v₀ < criticalTargetCells r` whenever
`u₀ ≠ criticalTargetCells r`, `i₀ ≥ 0`, and `v₀ ≥ 0`. -/
theorem finalTargetCells_lt_criticalTargetCells_of_ne (r : TargetCellRates) {u₀ i₀ v₀ : ℝ}
    (hne : u₀ ≠ criticalTargetCells r) (hi₀ : 0 ≤ i₀) (hv₀ : 0 ≤ v₀) :
    finalTargetCells r u₀ i₀ v₀ < criticalTargetCells r := by
  refine finalTargetCells_lt_critical_of_pos_lt fun hR ↦ ?_
  have hexpK : Real.exp (-initialConstant r i₀ v₀) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (initialConstant_nonneg r hi₀ hv₀))
  exact (mul_le_mul_of_nonneg_left hexpK (mul_nonneg hR.le (Real.exp_pos _).le)).trans_lt
    (by simpa using mul_exp_neg_lt_exp_neg_one (mt (reprodNumber_eq_one_iff r u₀).mpr hne))

/-- Exact identification of the asymptotic target-cell limit with `finalTargetCells` for any
untreated solution starting in `activeStateSetX`. -/
theorem IsUntreatedSol.tendsto_targetCells_eq_finalTargetCells {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) :
    Tendsto (fun t ↦ x t 0) atTop (𝓝 (finalTargetCells r (x₀ 0) (x₀ 1) (x₀ 2))) := by
  obtain ⟨u_inf, hu_mem, _, hlim⟩ := hx.exists_tendsto_stableEquilSet hx₀
  have hu0_lim : Tendsto (fun t ↦ x t 0) atTop (𝓝 u_inf) := by
    simpa [Function.comp_def, mkState_apply_zero] using
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto _).comp hlim
  have hu₀_pos : 0 < x₀ 0 := (mem_activeStateSetX_iff.mp hx₀).1
  have hfi_lim : Tendsto
      (fun t ↦ x t 0 + x t 1 + (r.delta / r.p) * x t 2 -
        criticalTargetCells r * Real.log (x t 0))
      atTop (𝓝 (u_inf - criticalTargetCells r * Real.log u_inf)) := by
    have hlog := (Real.continuousAt_log hu_mem.1.ne').tendsto.comp hu0_lim
    have hx₀X := activeStateSetX_subset_stateSetX hx₀
    simpa using (((hu0_lim.add (hx.tendsto_infectedCells_zero hx₀X)).add
      ((hx.tendsto_virusLoad_zero hx₀X).const_mul (r.delta / r.p))).sub
      (hlog.const_mul (criticalTargetCells r)))
  have hfi_eq : u_inf - criticalTargetCells r * Real.log u_inf =
      x₀ 0 + x₀ 1 + (r.delta / r.p) * x₀ 2 - criticalTargetCells r * Real.log (x₀ 0) :=
    tendsto_nhds_unique hfi_lim (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ (hx.firstIntegral_eq hu₀_pos ht).symm⟩))
  have hUc_pos := criticalTargetCells_pos r
  have hUc_ne := hUc_pos.ne'
  have hdiv_init : (x₀ 1 + (r.delta / r.p) * x₀ 2) / criticalTargetCells r =
      initialConstant r (x₀ 1) (x₀ 2) := by
    rw [criticalTargetCells_def, initialConstant_def]
    have hp := r.p_pos.ne'; have hβ := r.beta_pos.ne'
    have hc := r.c_pos.ne'; have hδ := r.delta_pos.ne'
    field_simp [hp, hβ, hc, hδ]
  have hlog_eq : Real.log (u_inf / criticalTargetCells r) - u_inf / criticalTargetCells r =
      Real.log (reprodNumber r (x₀ 0)) -
        (reprodNumber r (x₀ 0) + initialConstant r (x₀ 1) (x₀ 2)) := by
    rw [Real.log_div hu_mem.1.ne' hUc_ne, reprodNumber_eq_div_criticalTargetCells,
      Real.log_div hu₀_pos.ne' hUc_ne, ← hdiv_init]
    have hsc := congrArg (· / criticalTargetCells r) hfi_eq
    field_simp [hUc_ne] at hsc ⊢; linarith
  have hneg_eq : (-(u_inf / criticalTargetCells r)) * Real.exp (-(u_inf / criticalTargetCells r)) =
      -(reprodNumber r (x₀ 0) *
        Real.exp (-(reprodNumber r (x₀ 0) + initialConstant r (x₀ 1) (x₀ 2)))) := by
    have h := congrArg Real.exp hlog_eq
    have hR₀_pos : 0 < reprodNumber r (x₀ 0) := by
      rw [reprodNumber_eq_div_criticalTargetCells]; exact div_pos hu₀_pos hUc_pos
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hu_mem.1 hUc_pos),
      sub_eq_add_neg, Real.exp_add, Real.exp_log hR₀_pos] at h
    linarith
  have hw_ge : -1 ≤ -(u_inf / criticalTargetCells r) := by
    linarith [(div_lt_one hUc_pos).mpr hu_mem.2]
  have hu_eq : u_inf = finalTargetCells r (x₀ 0) (x₀ 1) (x₀ 2) := by
    have hW_eq : -(u_inf / criticalTargetCells r) = Real.lambertW
        (-(reprodNumber r (x₀ 0) *
          Real.exp (-(reprodNumber r (x₀ 0) + initialConstant r (x₀ 1) (x₀ 2))))) := by
      rw [← hneg_eq, Real.lambertW_mul_exp_self hw_ge]
    rw [finalTargetCells_def, ← hW_eq]; field_simp [hUc_ne]
  rwa [← hu_eq]

/-- Full equilibrium convergence to `mkState (finalTargetCells r (x₀ 0) (x₀ 1) (x₀ 2)) 0 0`
for any untreated solution starting in `activeStateSetX`. -/
theorem IsUntreatedSol.tendsto_equil_finalTargetCells {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) :
    Tendsto x atTop (𝓝 (mkState (finalTargetCells r (x₀ 0) (x₀ 1) (x₀ 2)) 0 0)) :=
  tendsto_mkState_of_coords (hx.tendsto_targetCells_eq_finalTargetCells hx₀)
    (hx.tendsto_infectedCells_zero (activeStateSetX_subset_stateSetX hx₀))
    (hx.tendsto_virusLoad_zero (activeStateSetX_subset_stateSetX hx₀))

/-! ### Stability and Instability of Equilibrium Sets (`Theorem \ref{theo:AS}`) -/

private noncomputable def lyapPhi (r : TargetCellRates) (u : ℝ) : ℝ :=
  u - criticalTargetCells r * Real.log u

private theorem continuousOn_lyapPhi (r : TargetCellRates) : ContinuousOn (lyapPhi r) (Ioi 0) :=
  continuousOn_id.sub (continuousOn_const.mul (Real.continuousOn_log.mono fun _ h ↦ h.ne'))

private theorem strictAntiOn_lyapPhi (r : TargetCellRates) :
    StrictAntiOn (lyapPhi r) (Ioc 0 (criticalTargetCells r)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (criticalTargetCells r))
    ((continuousOn_lyapPhi r).mono Ioc_subset_Ioi_self) fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  have hlog : HasDerivAt (fun s : ℝ ↦ s - criticalTargetCells r * Real.log s)
      (1 - criticalTargetCells r / u) u := by
    simpa [div_eq_mul_inv] using
      (hasDerivAt_id' u).fun_sub ((Real.hasDerivAt_log hu.1.ne').const_mul (criticalTargetCells r))
  change HasDerivAt (lyapPhi r) (1 - criticalTargetCells r / u) u at hlog
  rw [hlog.deriv]
  linarith [(one_lt_div hu.1).mpr hu.2]

private theorem infectPlusScaledVirus_antitone {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX)
    (hu_le : x₀ 0 ≤ criticalTargetCells r) :
    AntitoneOn (fun t ↦ untreatedSol r x₀ t 1 + (r.delta / r.p) * untreatedSol r x₀ t 2)
      (Ici 0) := by
  have hx := (untreatedSol_spec r hx₀).1
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (infectPlusScaledVirus_continuousOn hx)
    (f' := fun s ↦ r.beta * (untreatedSol r x₀ s 0 - criticalTargetCells r) *
      untreatedSol r x₀ s 2)
    (fun s hs ↦ (hasDerivWithinAt_infectPlusScaledVirus hx (interior_subset hs)).mono
      interior_subset) fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have hanti := hx.antitone_targetCells hx₀ le_rfl hs.le hs.le
  dsimp only at hanti; rw [hx.apply_zero] at hanti
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos r.beta_pos.le (sub_nonpos.mpr (hanti.trans hu_le)))
    (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ hs.le)).2.2

private theorem lyapunovStable_zero (r : TargetCellRates) {x_s : EuclideanSpace ℝ (Fin 3)}
    (hx_s0 : x_s 0 = 0) (hx_s1 : x_s 1 = 0) (hx_s2 : x_s 2 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX, dist x₀ x_s < δ → ∀ t ≥ (0 : ℝ),
      dist (untreatedSol r x₀ t) x_s < ε := by
  let M₀ : ℝ := max 1 (2 * r.p / r.c)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (ε / 4) (ε / (4 * M₀))
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by norm_num))
    (div_pos hε (mul_pos (by norm_num) hM₀_pos))
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hdist t ht ↦ ?_⟩
  have hx := (untreatedSol_spec r hx₀).1
  let x := untreatedSol r x₀
  have hx₀_nn := mem_stateSetX_iff.mp hx₀
  have hxt_nn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)
  have hd0 : x₀ 0 < δ := by
    have h := coord_dist_lt hdist 0; rwa [hx_s0, sub_zero, abs_of_nonneg hx₀_nn.1] at h
  have hd1 : x₀ 1 < δ := by
    have h := coord_dist_lt hdist 1; rwa [hx_s1, sub_zero, abs_of_nonneg hx₀_nn.2.1] at h
  have hd2 : x₀ 2 < δ := by
    have h := coord_dist_lt hdist 2; rwa [hx_s2, sub_zero, abs_of_nonneg hx₀_nn.2.2] at h
  have hδ_M₀ : M₀ * δ ≤ ε / 4 := by
    calc M₀ * δ ≤ M₀ * (ε / (4 * M₀)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM₀_pos.le
      _ = ε / 4 := by field_simp [hM₀_pos.ne']
  have hb := hx.bounds hx₀ ht
  have h0_lt : |x t 0 - x_s 0| < ε / 2 := by
    have hle0 : x t 0 ≤ x₀ 0 := by
      simpa [hx.apply_zero] using hx.antitone_targetCells hx₀ le_rfl ht ht
    rw [hx_s0, sub_zero, abs_of_nonneg hxt_nn.1]; linarith [min_le_left (ε / 4) (ε / (4 * M₀))]
  have h1_lt : |x t 1 - x_s 1| < ε / 2 := by
    rw [hx_s1, sub_zero, abs_of_nonneg hxt_nn.2.1]
    linarith [hxt_nn.1, hb.1, min_le_left (ε / 4) (ε / (4 * M₀))]
  have h2_lt : |x t 2 - x_s 2| < ε / 2 := by
    rw [hx_s2, sub_zero, abs_of_nonneg hxt_nn.2.2]
    refine hb.2.trans_lt (max_lt (by linarith [min_le_left (ε / 4) (ε / (4 * M₀))]) ?_)
    have hpr : r.p * (x₀ 0 + x₀ 1) / r.c < (2 * r.p / r.c) * δ := by
      calc r.p * (x₀ 0 + x₀ 1) / r.c = (r.p / r.c) * (x₀ 0 + x₀ 1) := by ring
        _ < (r.p / r.c) * (2 * δ) := mul_lt_mul_of_pos_left (by linarith) (div_pos r.p_pos r.c_pos)
        _ = (2 * r.p / r.c) * δ := by ring
    linarith [mul_le_mul_of_nonneg_right (le_max_right 1 (2 * r.p / r.c)) hδ_pos.le]
  exact norm_sub_lt_of_coords_lt hε h0_lt h1_lt h2_lt

private theorem lyapunovStable_pos (r : TargetCellRates) {x_s : EuclideanSpace ℝ (Fin 3)}
    (h0_pos : 0 < x_s 0) (hx_s_lt : x_s 0 < criticalTargetCells r)
    (hx_s1 : x_s 1 = 0) (hx_s2 : x_s 2 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x₀ ∈ stateSetX, dist x₀ x_s < δ → ∀ t ≥ (0 : ℝ),
      dist (untreatedSol r x₀ t) x_s < ε := by
  let u_lo : ℝ := max (x_s 0 / 2) (x_s 0 - ε / 2)
  have hu_lo_pos : 0 < u_lo := lt_of_lt_of_le (half_pos h0_pos) (le_max_left _ _)
  have hu_lo_lt : u_lo < x_s 0 := max_lt (by linarith) (by linarith)
  let η : ℝ := (lyapPhi r u_lo - lyapPhi r (x_s 0)) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr (strictAntiOn_lyapPhi r
    ⟨hu_lo_pos, hu_lo_lt.le.trans hx_s_lt.le⟩ ⟨h0_pos, hx_s_lt.le⟩ hu_lo_lt))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_lyapPhi r).continuousAt (Ioi_mem_nhds h0_pos)) η hη_pos
  have hdp : 0 < r.delta / r.p := div_pos r.delta_pos r.p_pos
  have hpd : 0 < r.p / r.delta := div_pos r.p_pos r.delta_pos
  let k : ℝ := 1 + r.delta / r.p + r.p / r.delta
  have hk_pos : 0 < k := add_pos (add_pos zero_lt_one hdp) hpd
  let δ : ℝ := min (min (x_s 0 / 2) ((criticalTargetCells r - x_s 0) / 2))
    (min δ₁ (min (ε / 2) (min (η / (1 + r.delta / r.p)) (ε / (2 * k)))))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos h0_pos) (half_pos (sub_pos.mpr hx_s_lt)))
      (lt_min hδ₁_pos (lt_min (half_pos hε)
        (lt_min (div_pos hη_pos (add_pos zero_lt_one hdp))
          (div_pos hε (mul_pos zero_lt_two hk_pos)))))
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hdist t ht ↦ ?_⟩
  have hx := (untreatedSol_spec r hx₀).1
  let x := untreatedSol r x₀
  have hx₀_nn := mem_stateSetX_iff.mp hx₀
  have hxt_nn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht)
  have hd0 := coord_dist_lt hdist 0
  have hd1 : x₀ 1 < δ := by
    have h := coord_dist_lt hdist 1; rwa [hx_s1, sub_zero, abs_of_nonneg hx₀_nn.2.1] at h
  have hd2 : x₀ 2 < δ := by
    have h := coord_dist_lt hdist 2; rwa [hx_s2, sub_zero, abs_of_nonneg hx₀_nn.2.2] at h
  have hx₀0_pos : 0 < x₀ 0 := by
    have hδ_half : δ ≤ x_s 0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [(abs_lt.mp hd0).1]
  have hx₀0_lt : x₀ 0 < criticalTargetCells r := by
    have hδ_uc : δ ≤ (criticalTargetCells r - x_s 0) / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith [(abs_lt.mp hd0).2]
  have hxt0_le : x t 0 ≤ x₀ 0 := by
    simpa [hx.apply_zero] using hx.antitone_targetCells hx₀ le_rfl ht ht
  let W : ℝ → ℝ := fun s ↦ x s 1 + (r.delta / r.p) * x s 2
  have hW_le0 : W t ≤ W 0 := infectPlusScaledVirus_antitone hx₀ hx₀0_lt.le le_rfl ht ht
  have hW0_lt : W 0 < (1 + r.delta / r.p) * δ := by
    have hx0_1 : x 0 1 = x₀ 1 := congrArg (· 1) hx.apply_zero
    have hx0_2 : x 0 2 = x₀ 2 := congrArg (· 2) hx.apply_zero
    dsimp only [W]; rw [hx0_1, hx0_2]
    linarith [mul_lt_mul_of_pos_left hd2 hdp]
  have hkδ : k * δ ≤ ε / 2 := by
    have hδ_k : δ ≤ ε / (2 * k) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
    calc k * δ ≤ k * (ε / (2 * k)) := mul_le_mul_of_nonneg_left hδ_k hk_pos.le
      _ = ε / 2 := by field_simp [hk_pos.ne']
  have h1_lt : |x t 1 - x_s 1| < ε / 2 := by
    rw [hx_s1, sub_zero, abs_of_nonneg hxt_nn.2.1]
    have hx1_le_W : x t 1 ≤ W t := le_add_of_nonneg_right (mul_nonneg hdp.le hxt_nn.2.2)
    have h1k : 1 + r.delta / r.p ≤ k := by dsimp [k]; linarith
    linarith [mul_le_mul_of_nonneg_right h1k hδ_pos.le]
  have h2_lt : |x t 2 - x_s 2| < ε / 2 := by
    rw [hx_s2, sub_zero, abs_of_nonneg hxt_nn.2.2]
    have hx2_le_W : x t 2 ≤ (r.p / r.delta) * W t := by
      calc x t 2 = (r.p / r.delta) * ((r.delta / r.p) * x t 2) := by
            field_simp [r.p_pos.ne', r.delta_pos.ne']
        _ ≤ (r.p / r.delta) * W t :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hxt_nn.2.1) hpd.le
    have h2k : (r.p / r.delta) * (1 + r.delta / r.p) ≤ k := by
      have hid : (r.p / r.delta) * (1 + r.delta / r.p) = r.p / r.delta + 1 := by
        field_simp [r.p_pos.ne', r.delta_pos.ne']
      dsimp [k]; linarith
    calc x t 2 ≤ (r.p / r.delta) * W t := hx2_le_W
      _ ≤ (r.p / r.delta) * W 0 := mul_le_mul_of_nonneg_left hW_le0 hpd.le
      _ < (r.p / r.delta) * ((1 + r.delta / r.p) * δ) := mul_lt_mul_of_pos_left hW0_lt hpd
      _ = ((r.p / r.delta) * (1 + r.delta / r.p)) * δ := by ring
      _ ≤ k * δ := mul_le_mul_of_nonneg_right h2k hδ_pos.le
      _ ≤ ε / 2 := hkδ
  have h0_lt : |x t 0 - x_s 0| < ε / 2 := by
    have hup : x t 0 < x_s 0 + ε / 2 := by
      have hδ_eps : δ ≤ ε / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(abs_lt.mp hd0).2]
    have hphi0 : lyapPhi r (x₀ 0) < lyapPhi r (x_s 0) + η := by
      have h := hδ₁ (hd0.trans_le ((min_le_right _ _).trans (min_le_left δ₁ _)))
      rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
    have hW0_eta : W 0 < η := by
      have hδ_eta : δ ≤ η / (1 + r.delta / r.p) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))
      have hp1 : 0 < 1 + r.delta / r.p := add_pos zero_lt_one hdp
      calc W 0 < (1 + r.delta / r.p) * δ := hW0_lt
        _ ≤ (1 + r.delta / r.p) * (η / (1 + r.delta / r.p)) :=
            mul_le_mul_of_nonneg_left hδ_eta hp1.le
        _ = η := mul_div_cancel₀ η hp1.ne'
    have hWt_nn : 0 ≤ W t := add_nonneg hxt_nn.2.1 (mul_nonneg hdp.le hxt_nn.2.2)
    have hfi_eq : lyapPhi r (x t 0) + W t = lyapPhi r (x₀ 0) + W 0 := by
      have h := hx.firstIntegral_eq hx₀0_pos ht
      have hx0_1 : x 0 1 = x₀ 1 := congrArg (· 1) hx.apply_zero
      have hx0_2 : x 0 2 = x₀ 2 := congrArg (· 2) hx.apply_zero
      simp only [lyapPhi, W, hx0_1, hx0_2]; linarith
    have hphi_t : lyapPhi r (x t 0) < lyapPhi r u_lo := by
      have hsum : lyapPhi r (x_s 0) + η + η = lyapPhi r u_lo := by dsimp [η]; ring
      linarith
    have hlow_u : u_lo < x t 0 := by
      by_contra hle; push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · linarith [heq ▸ hphi_t]
      · have hanti := strictAntiOn_lyapPhi r ⟨hx.targetCells_pos hx₀0_pos ht,
          (hxt0_le.trans_lt hx₀0_lt).le⟩ ⟨hu_lo_pos, hu_lo_lt.le.trans hx_s_lt.le⟩ hlt
        linarith
    exact abs_lt.mpr ⟨by linarith [(le_max_right _ _).trans_lt hlow_u], by linarith⟩
  exact norm_sub_lt_of_coords_lt hε h0_lt h1_lt h2_lt

/-- **Lyapunov stability of `stableEquilSet r`**: every equilibrium `x_s ∈ stableEquilSet r` is
Lyapunov stable relative to trajectories starting in `stateSetX`. -/
theorem lyapunovStable_stableEquilSet (r : TargetCellRates) :
    ∀ x_s ∈ stableEquilSet r, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x₀ ∈ stateSetX, dist x₀ x_s < δ → ∀ t ≥ (0 : ℝ),
        dist (untreatedSol r x₀ t) x_s < ε := by
  intro x_s hx_s ε hε
  rw [mem_stableEquilSet_iff] at hx_s
  rcases hx_s with ⟨hx_s0, hx_s_lt, hx_s1, hx_s2⟩
  rcases hx_s0.eq_or_lt with h0_eq | h0_pos
  · exact lyapunovStable_zero r h0_eq.symm hx_s1 hx_s2 hε
  · exact lyapunovStable_pos r h0_pos hx_s_lt hx_s1 hx_s2 hε

/-- **Minimality of `stableEquilSet r`** on `(0, U_c)`: every subcritical equilibrium
`mkState u_s 0 0` (`0 < u_s < U_c`) is approached by a trajectory starting arbitrarily close to it
in `activeStateSetX`. -/
theorem exists_mem_activeStateSetX_tendsto_mkState (r : TargetCellRates)
    {u_s : ℝ} (hu_s : u_s ∈ Ioo 0 (criticalTargetCells r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ activeStateSetX, dist x₀ (mkState u_s 0 0) < ε ∧
      Tendsto (untreatedSol r x₀) atTop (𝓝 (mkState u_s 0 0)) := by
  have hdp : 0 < r.delta / r.p := div_pos r.delta_pos r.p_pos
  have hpd : 0 < r.p / r.delta := div_pos r.p_pos r.delta_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_lyapPhi r).continuousAt (Ioi_mem_nhds hu_s.1))
    ((r.delta / r.p) * (ε / 2)) (mul_pos hdp (half_pos hε))
  let Δ : ℝ := min ((criticalTargetCells r - u_s) / 2) (min (ε / 3) (δ₁ / 2))
  have hΔ_pos : 0 < Δ :=
    lt_min (half_pos (sub_pos.mpr hu_s.2)) (lt_min (div_pos hε (by norm_num)) (half_pos hδ₁_pos))
  let u₀ : ℝ := u_s + Δ
  have hu₀_gt : u_s < u₀ := lt_add_of_pos_right u_s hΔ_pos
  have hu₀_lt : u₀ < criticalTargetCells r := by
    linarith [hu_s.2, min_le_left ((criticalTargetCells r - u_s) / 2) (min (ε / 3) (δ₁ / 2))]
  have hphi_lt : lyapPhi r u₀ < lyapPhi r u_s :=
    strictAntiOn_lyapPhi r ⟨hu_s.1, hu_s.2.le⟩ ⟨hu_s.1.trans hu₀_gt, hu₀_lt.le⟩ hu₀_gt
  let v₀ : ℝ := (r.p / r.delta) * (lyapPhi r u_s - lyapPhi r u₀)
  have hv₀_pos : 0 < v₀ := mul_pos hpd (sub_pos.mpr hphi_lt)
  have hv₀_lt : v₀ < ε / 2 := by
    have hdu : dist u₀ u_s < δ₁ := by
      rw [Real.dist_eq, show u₀ - u_s = Δ by ring, abs_of_pos hΔ_pos]
      have hΔ_le : Δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hphi_dist := hδ₁ hdu
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hphi_lt)] at hphi_dist
    have hid : (r.p / r.delta) * ((r.delta / r.p) * (ε / 2)) = ε / 2 := by
      field_simp [r.p_pos.ne', r.delta_pos.ne']
    exact (mul_lt_mul_of_pos_left hphi_dist hpd).trans_eq hid
  let x₀ : EuclideanSpace ℝ (Fin 3) := mkState u₀ 0 v₀
  have hx₀ : x₀ ∈ activeStateSetX := by
    rw [mem_activeStateSetX_iff]; exact ⟨hu_s.1.trans hu₀_gt, le_rfl, hv₀_pos⟩
  have hdist : dist x₀ (mkState u_s 0 0) < ε := by
    refine norm_sub_lt_of_coords_lt hε ?_ (by simp [x₀, hε]) ?_
    · rw [mkState_apply_zero, mkState_apply_zero, show u₀ - u_s = Δ by ring, abs_of_pos hΔ_pos]
      have hΔ_le : Δ ≤ ε / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · rw [mkState_apply_two, mkState_apply_two, sub_zero, abs_of_pos hv₀_pos]; exact hv₀_lt
  refine ⟨x₀, hx₀, hdist, ?_⟩
  have hx₀X : x₀ ∈ stateSetX := activeStateSetX_subset_stateSetX hx₀
  have hx := (untreatedSol_spec r hx₀X).1
  obtain ⟨u_inf, hu_inf_mem, _, hlim⟩ := hx.exists_tendsto_stableEquilSet hx₀
  have hu0_lim : Tendsto (fun t ↦ untreatedSol r x₀ t 0) atTop (𝓝 u_inf) := by
    simpa [Function.comp_def, mkState_apply_zero] using
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto _).comp hlim
  have hfi_lim : Tendsto (fun t ↦ lyapPhi r (untreatedSol r x₀ t 0) +
      untreatedSol r x₀ t 1 + (r.delta / r.p) * untreatedSol r x₀ t 2)
      atTop (𝓝 (lyapPhi r u_inf)) := by
    have hlog := (Real.continuousAt_log hu_inf_mem.1.ne').tendsto.comp hu0_lim
    simpa [lyapPhi] using ((hu0_lim.sub (hlog.const_mul (criticalTargetCells r))).add
      (hx.tendsto_infectedCells_zero hx₀X)).add
        ((hx.tendsto_virusLoad_zero hx₀X).const_mul (r.delta / r.p))
  have hfi_const : ∀ t ≥ (0 : ℝ),
      lyapPhi r (untreatedSol r x₀ t 0) + untreatedSol r x₀ t 1 +
        (r.delta / r.p) * untreatedSol r x₀ t 2 = lyapPhi r u_s := fun t ht ↦ by
    have hfi := hx.firstIntegral_eq (hu_s.1.trans hu₀_gt) ht
    have hv₀_eq : (r.delta / r.p) * v₀ = lyapPhi r u_s - lyapPhi r u₀ := by
      dsimp [v₀]; field_simp [r.delta_pos.ne', r.p_pos.ne']
    have hx₀0 : x₀ 0 = u₀ := rfl; have hx₀1 : x₀ 1 = 0 := rfl; have hx₀2 : x₀ 2 = v₀ := rfl
    rw [hx₀0, hx₀1, hx₀2] at hfi
    simp only [lyapPhi] at hv₀_eq ⊢; linarith [hfi, hv₀_eq]
  have hu_eq : u_inf = u_s :=
    (strictAntiOn_lyapPhi r).injOn ⟨hu_inf_mem.1, hu_inf_mem.2.le⟩ ⟨hu_s.1, hu_s.2.le⟩
      (tendsto_nhds_unique hfi_lim (tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ (hfi_const t ht).symm⟩)))
  rwa [hu_eq] at hlim

/-- **Minimality of `stableEquilSet r` at `U_s = 0`**: the zero equilibrium `mkState 0 0 0` is
approached by non-equilibrium trajectories starting arbitrarily close to it in `stateSetX`. -/
theorem exists_mem_stateSetX_ne_equilSet_tendsto_zero (r : TargetCellRates)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ stateSetX, x₀ ∉ equilSet ∧ dist x₀ (mkState 0 0 0) < ε ∧
      Tendsto (untreatedSol r x₀) atTop (𝓝 (mkState 0 0 0)) := by
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  let x₀ : EuclideanSpace ℝ (Fin 3) := mkState 0 0 (ε / 3)
  have hx₀ : x₀ ∈ stateSetX := by rw [mem_stateSetX_iff]; exact ⟨le_rfl, le_rfl, hε3.le⟩
  have hx₀_ne : x₀ ∉ equilSet := by
    rw [mem_equilSet_iff]; rintro ⟨_, _, h2⟩
    have hv : x₀ 2 = ε / 3 := rfl; linarith
  have hdist : dist x₀ (mkState 0 0 0) < ε := by
    refine norm_sub_lt_of_coords_lt hε (by simp [x₀, hε]) (by simp [x₀, hε]) ?_
    rw [mkState_apply_two, mkState_apply_two, sub_zero, abs_of_pos hε3]; linarith
  refine ⟨x₀, hx₀, hx₀_ne, hdist, ?_⟩
  have hx := (untreatedSol_spec r hx₀).1
  have hu0 : Tendsto (fun t ↦ untreatedSol r x₀ t 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ ?_⟩)
    have he := hx.targetCells_eq_exp ht
    have hx₀0 : x₀ 0 = 0 := rfl; rw [hx₀0, zero_mul] at he; exact he.symm
  exact tendsto_mkState_of_coords hu0 (hx.tendsto_infectedCells_zero hx₀)
    (hx.tendsto_virusLoad_zero hx₀)

/-- Every trajectory starting at any non-equilibrium state `x₀ ∈ stateSetX \ equilSet` converges
to a subcritical healthy equilibrium in `stableEquilSet r`. -/
theorem exists_tendsto_stableEquilSet_of_notMem_equilSet (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX) (hne : x₀ ∉ equilSet) :
    ∃ x_s ∈ stableEquilSet r, Tendsto (untreatedSol r x₀) atTop (𝓝 x_s) := by
  have hx := (untreatedSol_spec r hx₀).1
  have hx₀_nn := mem_stateSetX_iff.mp hx₀
  rcases hx₀_nn.1.eq_or_lt with h0_eq | h0_pos
  · refine ⟨mkState 0 0 0, mem_stableEquilSet_iff.mpr
      ⟨le_rfl, criticalTargetCells_pos r, rfl, rfl⟩, ?_⟩
    have hu0 : Tendsto (fun t ↦ untreatedSol r x₀ t 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ by
        have he := hx.targetCells_eq_exp ht
        rw [← h0_eq, zero_mul] at he; exact he.symm⟩)
    exact tendsto_mkState_of_coords hu0 (hx.tendsto_infectedCells_zero hx₀)
      (hx.tendsto_virusLoad_zero hx₀)
  · rcases hx₀_nn.2.2.eq_or_lt with h2_eq | h2_pos
    · have h1_pos : 0 < x₀ 1 := hx₀_nn.2.1.lt_of_ne' fun h1_eq ↦
        hne (mem_equilSet_iff.mpr ⟨hx₀_nn.1, h1_eq, h2_eq.symm⟩)
      have h1_all : ∀ s ∈ Icc (0 : ℝ) 1, 0 < untreatedSol r x₀ s 1 := fun s hs ↦ by
        let g : ℝ → ℝ := fun τ ↦ untreatedSol r x₀ τ 1 * Real.exp (r.delta * τ)
        have hg_cont : ContinuousOn g (Icc 0 1) :=
          ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
            (hx.continuousOn.mono Icc_subset_Ici_self)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        have hg_mono : MonotoneOn g (Icc 0 1) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hg_cont
            (f' := fun τ ↦ r.beta * untreatedSol r x₀ τ 0 * untreatedSol r x₀ τ 2 *
              Real.exp (r.delta * τ)) (fun τ hτ ↦ ?_) fun τ hτ ↦ ?_
          · rw [interior_Icc] at hτ
            have hd1 := (hx.hasDerivAt_coords hτ.1).2.1
            have hd_e : HasDerivAt (fun z ↦ Real.exp (r.delta * z))
                (r.delta * Real.exp (r.delta * τ)) τ :=
              (((hasDerivAt_id' τ).const_mul r.delta).exp).congr_deriv (by ring)
            exact (by convert hd1.mul hd_e using 1; ring :
              HasDerivAt g _ τ).hasDerivWithinAt
          · rw [interior_Icc] at hτ
            have hnn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ hτ.1.le)
            exact mul_nonneg (mul_nonneg (mul_nonneg r.beta_pos.le hnn.1) hnn.2.2)
              (Real.exp_pos _).le
        have hg0 : 0 < g 0 := by simpa [g, hx.apply_zero] using h1_pos
        exact pos_of_mul_pos_left (hg0.trans_le (hg_mono ⟨le_rfl, zero_le_one⟩ hs hs.1))
          (Real.exp_pos _).le
      have hv1_pos : 0 < untreatedSol r x₀ 1 2 := by
        let h : ℝ → ℝ := fun τ ↦ untreatedSol r x₀ τ 2 * Real.exp (r.c * τ)
        have hh_cont : ContinuousOn h (Icc 0 1) :=
          ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
            (hx.continuousOn.mono Icc_subset_Ici_self)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        have hh_mono : StrictMonoOn h (Icc 0 1) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hh_cont fun τ hτ ↦ ?_
          rw [interior_Icc] at hτ
          have hd2 := (hx.hasDerivAt_coords hτ.1).2.2
          have hd_e : HasDerivAt (fun z ↦ Real.exp (r.c * z)) (r.c * Real.exp (r.c * τ)) τ :=
            (((hasDerivAt_id' τ).const_mul r.c).exp).congr_deriv (by ring)
          rw [(by convert hd2.mul hd_e using 1; ring :
            HasDerivAt h (r.p * untreatedSol r x₀ τ 1 * Real.exp (r.c * τ)) τ).deriv]
          exact mul_pos (mul_pos r.p_pos (h1_all τ (Ioo_subset_Icc_self hτ))) (Real.exp_pos _)
        have hh0 : 0 ≤ h 0 := by simp [h, hx.apply_zero, ← h2_eq]
        exact pos_of_mul_pos_left
          (hh0.trans_lt (hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one))
          (Real.exp_pos _).le
      let y₀ := untreatedSol r x₀ 1
      have hy₀ : y₀ ∈ activeStateSetX := mem_activeStateSetX_iff.mpr
        ⟨hx.targetCells_pos h0_pos zero_le_one,
          (mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ zero_le_one)).2.1, hv1_pos⟩
      let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ untreatedSol r x₀ (s + 1)
      have hy : IsUntreatedSol r y₀ y := by
        rw [isUntreatedSol_iff, ODE.isGlobalForwardODESol_iff]
        refine ⟨by simp [y, y₀], fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
        have hs1 : 0 < s + 1 := by linarith [mem_Ici.mp hs]
        have hc := hx.hasDerivAt_coords hs1
        have hin : HasDerivAt (fun z : ℝ ↦ z + 1) 1 s := (hasDerivAt_id' s).add_const 1
        have h0 : HasDerivAt (fun τ ↦ y τ 0) (-(r.beta * y s 0 * y s 2)) s := by
          simpa [Function.comp_def, y] using hc.1.comp s hin
        have h1 : HasDerivAt (fun τ ↦ y τ 1) (r.beta * y s 0 * y s 2 - r.delta * y s 1) s := by
          simpa [Function.comp_def, y] using hc.2.1.comp s hin
        have h2 : HasDerivAt (fun τ ↦ y τ 2) (r.p * y s 1 - r.c * y s 2) s := by
          simpa [Function.comp_def, y] using hc.2.2.comp s hin
        have hd : HasDerivAt y (targetCellField r (y s)) s := by
          rw [targetCellField_def]
          exact hasDerivAt_of_coords h0 h1 h2
        exact hd.hasDerivWithinAt
      obtain ⟨u_inf, _, hmem_s, hlim_y⟩ := hy.exists_tendsto_stableEquilSet hy₀
      refine ⟨mkState u_inf 0 0, hmem_s, ?_⟩
      exact (hlim_y.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).congr
        fun t ↦ by simp [y]
    · obtain ⟨u_inf, _, hmem_s, hlim⟩ := hx.exists_tendsto_stableEquilSet
        (mem_activeStateSetX_iff.mpr ⟨h0_pos, hx₀_nn.2.1, h2_pos⟩)
      exact ⟨mkState u_inf 0 0, hmem_s, hlim⟩

/-- No singleton equilibrium `{x_s}` in `stableEquilSet r` is attractive in `stateSetX`: every
neighborhood of `x_s` contains initial states in `activeStateSetX` whose trajectories converge to
a distinct equilibrium in `stableEquilSet r`. -/
theorem not_attractive_singleton_stableEquilSet (r : TargetCellRates)
    {x_s : EuclideanSpace ℝ (Fin 3)} (hx_s : x_s ∈ stableEquilSet r) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ activeStateSetX, dist x₀ x_s < ε ∧
      ∃ y_s ∈ stableEquilSet r, y_s ≠ x_s ∧ Tendsto (untreatedSol r x₀) atTop (𝓝 y_s) := by
  obtain ⟨hx_s0, hx_s_lt, hx_s1, hx_s2⟩ := mem_stableEquilSet_iff.mp hx_s
  have hx_s_eq : x_s = mkState (x_s 0) 0 0 :=
    state_ext_coords rfl hx_s1 hx_s2
  let δ_u : ℝ := min (ε / 5) ((criticalTargetCells r - x_s 0) / 2)
  have hδ_u_pos : 0 < δ_u :=
    lt_min (div_pos hε (by norm_num)) (half_pos (sub_pos.mpr hx_s_lt))
  let u' : ℝ := x_s 0 + δ_u
  have hu'_pos : 0 < u' := add_pos_of_nonneg_of_pos hx_s0 hδ_u_pos
  have hu'_lt : u' < criticalTargetCells r := by
    dsimp [u', δ_u]; linarith [min_le_right (ε / 5) ((criticalTargetCells r - x_s 0) / 2)]
  obtain ⟨x₀, hx₀, hdist_u', hlim⟩ := exists_mem_activeStateSetX_tendsto_mkState r
    ⟨hu'_pos, hu'_lt⟩ (half_pos hε)
  have hdist_xs : dist (mkState u' 0 0) x_s < ε / 2 := by
    rw [hx_s_eq]
    refine norm_sub_lt_of_coords_lt (half_pos hε) ?_ (by simp [hε]) (by simp [hε])
    rw [mkState_apply_zero, mkState_apply_zero, show u' - x_s 0 = δ_u by dsimp [u']; ring,
      abs_of_pos hδ_u_pos]
    have hle : δ_u ≤ ε / 5 := min_le_left _ _
    linarith
  refine ⟨x₀, hx₀, (dist_triangle x₀ (mkState u' 0 0) x_s).trans_lt (by linarith),
    mkState u' 0 0, mem_stableEquilSet_iff.mpr ⟨hu'_pos.le, hu'_lt, rfl, rfl⟩,
    fun heq ↦ ?_, hlim⟩
  have h0_eq : u' = x_s 0 := congrArg (· 0) heq
  linarith

/-- **Instability of supercritical equilibria in `unstableEquilSet r`**: for every
`u_s > criticalTargetCells r` and `ε > 0`, there is a state `x₀ ∈ activeStateSetX` within `ε` of
`mkState u_s 0 0` whose trajectory remains at distance at least `u_s - criticalTargetCells r` for
all sufficiently large `t`. -/
theorem not_stable_unstableEquilSet (r : TargetCellRates) {u_s : ℝ}
    (hu_s : criticalTargetCells r < u_s) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ activeStateSetX, dist x₀ (mkState u_s 0 0) < ε ∧
      ∀ᶠ t in atTop,
        u_s - criticalTargetCells r ≤ dist (untreatedSol r x₀ t) (mkState u_s 0 0) := by
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  let x₀ : EuclideanSpace ℝ (Fin 3) := mkState u_s 0 (ε / 3)
  have hx₀ : x₀ ∈ activeStateSetX := by
    rw [mem_activeStateSetX_iff]; exact ⟨(criticalTargetCells_pos r).trans hu_s, le_rfl, hε3⟩
  have hdist : dist x₀ (mkState u_s 0 0) < ε := by
    refine norm_sub_lt_of_coords_lt hε (by simp [x₀, hε]) (by simp [x₀, hε]) ?_
    rw [mkState_apply_two, mkState_apply_two, sub_zero, abs_of_pos hε3]; linarith
  refine ⟨x₀, hx₀, hdist, ?_⟩
  have hx := (untreatedSol_spec r (activeStateSetX_subset_stateSetX hx₀)).1
  obtain ⟨u_inf, hu_inf_mem, _, hlim⟩ := hx.exists_tendsto_stableEquilSet hx₀
  have hdist_lim : Tendsto (fun t ↦ dist (untreatedSol r x₀ t) (mkState u_s 0 0)) atTop
      (𝓝 (dist (mkState u_inf 0 0) (mkState u_s 0 0))) :=
    (continuous_id.dist continuous_const).continuousAt.tendsto.comp hlim
  have hgap : u_s - criticalTargetCells r < dist (mkState u_inf 0 0) (mkState u_s 0 0) := by
    have h0 : |u_inf - u_s| ≤ dist (mkState u_inf 0 0) (mkState u_s 0 0) := by
      simpa [Real.dist_eq] using PiLp.dist_apply_le (mkState u_inf 0 0) (mkState u_s 0 0) 0
    rw [abs_sub_comm, abs_of_pos (by linarith [hu_inf_mem.2])] at h0
    linarith [hu_inf_mem.2]
  exact (hdist_lim.eventually (Ioi_mem_nhds hgap)).mono fun _ h ↦ h.le

/-! ### Dependence of the Asymptotic Limit on Initial Conditions (`Property \ref{prop:infcond}`) -/

private theorem hasDerivAt_neg_mul_exp (R : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(s * Real.exp (-s))) ((R - 1) * Real.exp (-R)) R := by
  convert ((hasDerivAt_id' R).fun_mul ((hasDerivAt_id' R).fun_neg.exp)).fun_neg using 1
  ring

private theorem strictAntiOn_neg_mul_exp :
    StrictAntiOn (fun R : ℝ ↦ -(R * Real.exp (-R))) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (by fun_prop) fun R hR ↦ ?_
  rw [interior_Icc] at hR; rw [(hasDerivAt_neg_mul_exp R).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hR.2) (Real.exp_pos _)

private theorem strictMonoOn_neg_mul_exp :
    StrictMonoOn (fun R : ℝ ↦ -(R * Real.exp (-R))) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (by fun_prop) fun R hR ↦ ?_
  rw [interior_Ici] at hR; rw [(hasDerivAt_neg_mul_exp R).deriv]
  exact mul_pos (sub_pos.mpr hR) (Real.exp_pos _)

private theorem finalTargetCells_lt_of_neg_mul_exp_lt {r : TargetCellRates}
    {u₁ u₂ i₀ v₀ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hi₀ : 0 ≤ i₀) (hv₀ : 0 ≤ v₀)
    (hlt : -(reprodNumber r u₂ * Real.exp (-reprodNumber r u₂)) <
      -(reprodNumber r u₁ * Real.exp (-reprodNumber r u₁))) :
    finalTargetCells r u₁ i₀ v₀ < finalTargetCells r u₂ i₀ v₀ := by
  have hz_lt : -(reprodNumber r u₂ * Real.exp (-(reprodNumber r u₂ + initialConstant r i₀ v₀))) <
      -(reprodNumber r u₁ * Real.exp (-(reprodNumber r u₁ + initialConstant r i₀ v₀))) := by
    have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-initialConstant r i₀ v₀))
    rw [show -(reprodNumber r u₂ * Real.exp (-(reprodNumber r u₂ + initialConstant r i₀ v₀))) =
        -(reprodNumber r u₂ * Real.exp (-reprodNumber r u₂)) *
          Real.exp (-initialConstant r i₀ v₀) by rw [neg_add, Real.exp_add]; ring,
      show -(reprodNumber r u₁ * Real.exp (-(reprodNumber r u₁ + initialConstant r i₀ v₀))) =
        -(reprodNumber r u₁ * Real.exp (-reprodNumber r u₁)) *
          Real.exp (-initialConstant r i₀ v₀) by rw [neg_add, Real.exp_add]; ring]
    exact hmul
  have hW_lt := Real.lambertW_strictMonoOn (neg_reprodNumber_mul_exp_mem_Icc r hu₂ hi₀ hv₀).1
    (neg_reprodNumber_mul_exp_mem_Icc r hu₁ hi₀ hv₀).1 hz_lt
  simp only [finalTargetCells_def]
  exact mul_lt_mul_of_neg_left hW_lt (neg_lt_zero.mpr (criticalTargetCells_pos r))

/-- Low-cell limit of the final target-cell count: `finalTargetCells r u₀ i₀ v₀ → 0` as
`u₀ → 0⁺` for any `i₀, v₀ : ℝ`. -/
theorem tendsto_finalTargetCells_zero (r : TargetCellRates) (i₀ v₀ : ℝ) :
    Tendsto (fun u₀ ↦ finalTargetCells r u₀ i₀ v₀) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun u₀ ↦
    -(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)))
  have hg_cont : Continuous g := by
    have hR : Continuous (fun u₀ ↦ reprodNumber r u₀) := by simp only [reprodNumber_def]; fun_prop
    dsimp [g]; fun_prop
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h0 : g 0 = 0 := by simp [g, reprodNumber_def]
    simpa [h0] using (hg_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hW_lim : Tendsto (fun u₀ ↦ Real.lambertW (g u₀)) (𝓝[>] 0) (𝓝 0) := by
    have hW_cont := Real.continuousAt_lambertW (neg_lt_zero.mpr (Real.exp_pos (-1)))
    simpa [Function.comp_def, Real.lambertW_zero] using hW_cont.tendsto.comp hg_lim
  simpa [finalTargetCells_def, g] using hW_lim.const_mul (-(criticalTargetCells r))

/-- High-cell limit of the final target-cell count: `finalTargetCells r u₀ i₀ v₀ → 0` as
`u₀ → +∞` for any `i₀, v₀ : ℝ`. -/
theorem tendsto_finalTargetCells_atTop (r : TargetCellRates) (i₀ v₀ : ℝ) :
    Tendsto (fun u₀ ↦ finalTargetCells r u₀ i₀ v₀) atTop (𝓝 0) := by
  have hR_top : Tendsto (fun u₀ ↦ reprodNumber r u₀) atTop atTop := by
    rw [show (fun u₀ ↦ reprodNumber r u₀) = fun u₀ ↦ u₀ / criticalTargetCells r from
      funext (reprodNumber_eq_div_criticalTargetCells r)]
    exact tendsto_id.atTop_div_const (criticalTargetCells_pos r)
  have hpow : Tendsto (fun R : ℝ ↦ R * Real.exp (-R)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have harg_lim : Tendsto
      (fun u₀ ↦ -(reprodNumber r u₀ *
        Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun u₀ ↦
        -((reprodNumber r u₀ * Real.exp (-reprodNumber r u₀)) *
          Real.exp (-initialConstant r i₀ v₀))) atTop (𝓝 0) := by
      simpa using ((hpow.comp hR_top).mul_const (Real.exp (-initialConstant r i₀ v₀))).neg
    refine hlim.congr fun u₀ ↦ ?_
    rw [neg_add, Real.exp_add]; ring
  have hW_lim : Tendsto
      (fun u₀ ↦ Real.lambertW
        (-(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r i₀ v₀)))))
      atTop (𝓝 0) := by
    have hW_cont := Real.continuousAt_lambertW (neg_lt_zero.mpr (Real.exp_pos (-1)))
    simpa [Function.comp_def, Real.lambertW_zero] using hW_cont.tendsto.comp harg_lim
  simpa [finalTargetCells_def] using hW_lim.const_mul (-(criticalTargetCells r))

/-- Joint critical-threshold limit of the final target-cell count:
`finalTargetCells r u₀ 0 v₀ → U_c` jointly as `(u₀, v₀) → (U_c, 0)` within `(0, ∞) × [0, ∞)`. -/
theorem tendsto_finalTargetCells_joint_critical (r : TargetCellRates) :
    Tendsto (fun q : ℝ × ℝ ↦ finalTargetCells r q.1 0 q.2)
      (𝓝[Ioi 0 ×ˢ Ici 0] (criticalTargetCells r, 0)) (𝓝 (criticalTargetCells r)) := by
  let g : ℝ × ℝ → ℝ := fun q ↦
    -(reprodNumber r q.1 * Real.exp (-(reprodNumber r q.1 + initialConstant r 0 q.2)))
  have hg_cont : Continuous g := by
    have hR : Continuous (fun q : ℝ × ℝ ↦ reprodNumber r q.1) := by
      simp only [reprodNumber_def]; exact continuous_fst.mul continuous_const
    have hK : Continuous (fun q : ℝ × ℝ ↦ initialConstant r 0 q.2) := by
      simp only [initialConstant_def]
      exact continuous_const.mul (continuous_const.add continuous_snd)
    exact (hR.mul (Real.continuous_exp.comp (hR.add hK).neg)).neg
  have hg_at : g (criticalTargetCells r, 0) = -Real.exp (-1) := by
    simp [g, (reprodNumber_eq_one_iff r (criticalTargetCells r)).mp rfl]
  have hg_within : Tendsto g (𝓝[Ioi 0 ×ˢ Ici 0] (criticalTargetCells r, 0))
      (𝓝[Ici (-Real.exp (-1))] (-Real.exp (-1))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [hg_at] using (hg_cont.continuousAt (x := (criticalTargetCells r, 0))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (neg_reprodNumber_mul_exp_mem_Icc r hq.1.le le_rfl hq.2).1
  have hW_lim : Tendsto (fun q : ℝ × ℝ ↦ Real.lambertW (g q))
      (𝓝[Ioi 0 ×ˢ Ici 0] (criticalTargetCells r, 0)) (𝓝 (-1)) := by
    have hW := (Real.continuousOn_lambertW (-Real.exp (-1)) self_mem_Ici).tendsto
    rw [Real.lambertW_neg_exp_neg_one] at hW
    exact hW.comp hg_within
  simpa [finalTargetCells_def, g] using hW_lim.const_mul (-(criticalTargetCells r))

/-- For any fixed `v₀ > 0`, `u₀ ↦ finalTargetCells r u₀ 0 v₀` does not converge to `U_c` as
`u₀ → U_c` (explaining the joint-limit hypothesis in `tendsto_finalTargetCells_joint_critical`). -/
theorem not_tendsto_finalTargetCells_critical_of_pos_virusLoad (r : TargetCellRates)
    {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ¬ Tendsto (fun u₀ ↦ finalTargetCells r u₀ 0 v₀)
        (𝓝 (criticalTargetCells r)) (𝓝 (criticalTargetCells r)) := by
  intro hlim
  let g : ℝ → ℝ := fun u₀ ↦
    -(reprodNumber r u₀ * Real.exp (-(reprodNumber r u₀ + initialConstant r 0 v₀)))
  have hg_cont : Continuous g := by
    have hR : Continuous (fun u₀ ↦ reprodNumber r u₀) := by simp only [reprodNumber_def]; fun_prop
    dsimp [g]; fun_prop
  have hg_gt : -Real.exp (-1) < g (criticalTargetCells r) := by
    have hK_pos := initialConstant_pos r le_rfl hv₀
    have hexp_lt : Real.exp (-(1 + initialConstant r 0 v₀)) < Real.exp (-1) :=
      Real.exp_lt_exp.mpr (by linarith)
    simpa [g, (reprodNumber_eq_one_iff r (criticalTargetCells r)).mp rfl] using hexp_lt
  have hW_lim : Tendsto (fun u₀ ↦ finalTargetCells r u₀ 0 v₀) (𝓝 (criticalTargetCells r))
      (𝓝 (finalTargetCells r (criticalTargetCells r) 0 v₀)) := by
    have hcomp := (Real.continuousAt_lambertW hg_gt).tendsto.comp hg_cont.continuousAt.tendsto
    simpa [finalTargetCells_def, g] using hcomp.const_mul (-(criticalTargetCells r))
  exact (finalTargetCells_lt_criticalTargetCells r (criticalTargetCells r) le_rfl hv₀).ne
    (tendsto_nhds_unique hW_lim hlim)

/-- Subcritical strict monotonicity of the final target-cell count: for any `i₀ ≥ 0` and `v₀ ≥ 0`,
`u₀ ↦ finalTargetCells r u₀ i₀ v₀` is strictly increasing on `(0, U_c]`. -/
theorem finalTargetCells_strictMonoOn_lt_critical (r : TargetCellRates) {i₀ v₀ : ℝ}
    (hi₀ : 0 ≤ i₀) (hv₀ : 0 ≤ v₀) :
    StrictMonoOn (fun u₀ ↦ finalTargetCells r u₀ i₀ v₀) (Ioc 0 (criticalTargetCells r)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hUc := criticalTargetCells_pos r
  have hR₁ : reprodNumber r u₁ ∈ Icc 0 1 := by
    rw [mem_Icc, reprodNumber_eq_div_criticalTargetCells]
    exact ⟨(div_pos hu₁.1 hUc).le, (div_le_one hUc).mpr hu₁.2⟩
  have hR₂ : reprodNumber r u₂ ∈ Icc 0 1 := by
    rw [mem_Icc, reprodNumber_eq_div_criticalTargetCells]
    exact ⟨(div_pos hu₂.1 hUc).le, (div_le_one hUc).mpr hu₂.2⟩
  have hR_lt : reprodNumber r u₁ < reprodNumber r u₂ := by
    simp only [reprodNumber_eq_div_criticalTargetCells]; exact div_lt_div_of_pos_right hlt hUc
  exact finalTargetCells_lt_of_neg_mul_exp_lt hu₁.1.le hu₂.1.le hi₀ hv₀
    (strictAntiOn_neg_mul_exp hR₁ hR₂ hR_lt)

/-- Supercritical strict antitonicity of the final target-cell count: for any `i₀ ≥ 0` and `v₀ ≥ 0`,
`u₀ ↦ finalTargetCells r u₀ i₀ v₀` is strictly decreasing on `[U_c, ∞)`. -/
theorem finalTargetCells_strictAntiOn_gt_critical (r : TargetCellRates) {i₀ v₀ : ℝ}
    (hi₀ : 0 ≤ i₀) (hv₀ : 0 ≤ v₀) :
    StrictAntiOn (fun u₀ ↦ finalTargetCells r u₀ i₀ v₀) (Ici (criticalTargetCells r)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hUc := criticalTargetCells_pos r
  have hR₁ : reprodNumber r u₁ ∈ Ici 1 := by
    rw [mem_Ici, reprodNumber_eq_div_criticalTargetCells, one_le_div hUc]; exact hu₁
  have hR₂ : reprodNumber r u₂ ∈ Ici 1 := by
    rw [mem_Ici, reprodNumber_eq_div_criticalTargetCells, one_le_div hUc]; exact hu₂
  have hR_lt : reprodNumber r u₁ < reprodNumber r u₂ := by
    simp only [reprodNumber_eq_div_criticalTargetCells]; exact div_lt_div_of_pos_right hlt hUc
  exact finalTargetCells_lt_of_neg_mul_exp_lt (hUc.le.trans hu₂) (hUc.le.trans hu₁)
    hi₀ hv₀ (strictMonoOn_neg_mul_exp hR₁ hR₂ hR_lt)

end Papers.arxiv_2012_15585
