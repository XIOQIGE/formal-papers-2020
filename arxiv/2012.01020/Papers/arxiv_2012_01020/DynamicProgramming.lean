module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi and Amir G. Aghdam,
   "A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains",
   arXiv:2012.01020 (v1), https://arxiv.org/abs/2012.01020v1. Original paper copyright (c) 2020
   Jalal Arabneydi and Amir G. Aghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2012_01020.Model

/-!
# Deterministic and Mean-Field Sharing Dynamic Programs and Value-Function Regularity

Formalization of the deterministic mean-field dynamic program, the finite-population mean-field
sharing dynamic program (including a complete proof of the cited optimality decomposition of
`[JalalCDC2014, Theorem 1]`), and the Lipschitz regularity analysis of the deterministic value
function from Section III and Appendix B of Jalal Arabneydi and Amir G. Aghdam,
*"A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains"*
(`arXiv:2012.01020v1`).

## Main declarations

- **Deterministic mean-field dynamic program**:
  `MeanFieldModel.hatV`,
  `MeanFieldModel.hatV_nonneg`,
  `MeanFieldModel.hatV_castSucc_le`,
  `MeanFieldModel.IsHatVArgmin`,
  `MeanFieldModel.optDetPolicy`,
  `MeanFieldModel.detMeanFieldPath`,
  `MeanFieldModel.hatV_zero_le_sum_hatC`,
  `MeanFieldModel.hatV_zero_eq_sum_hatC`,
  `MeanFieldModel.certaintyEquivMeanFieldPath`,
  `MeanFieldModel.certaintyEquivStrategy`.
- **Mean-field sharing dynamic program and `[JalalCDC2014, Theorem 1]`**:
  `MeanFieldModel.condExpNext`,
  `MeanFieldModel.condExpNext_eq_of_empiricalDist_eq`,
  `MeanFieldModel.sum_prod_transProb_eq_one`,
  `MeanFieldModel.abs_condExpNext_sub_const_le`,
  `MeanFieldModel.mfsV`,
  `MeanFieldModel.optMFSPolicy`,
  `MeanFieldModel.optimalMFSStrategy`,
  `MeanFieldModel.IsPopulationRealization.integral_mfsV_zero_le_expectedCost`,
  `MeanFieldModel.IsPopulationRealization.expectedCost_optimalMFSStrategy`,
  `MeanFieldModel.IsPopulationRealization.optimalMFSCost_eq_integral_mfsV`,
  `MeanFieldModel.popOptimalMFSCost_eq_integral_mfsV`.
- **Value-function Lipschitz counterexample and repaired regularity theorems**:
  `unitCubeLipCounterexampleModel`,
  `isMeanFieldLipschitz_unitCubeLipCounterexampleModel`,
  `hatF_notMem_unitCube_counterexample`,
  `not_exists_lipschitz_hatV_unitCube_counterexample`,
  `MeanFieldModel.exists_lipschitz_hatV_discreteSimplex`,
  `MeanFieldModel.hatVLipConst`,
  `MeanFieldModel.abs_hatV_sub_le_of_mem_discreteSimplex`,
  `MeanFieldModel.IsBoxLipschitz`,
  `MeanFieldModel.exists_lipschitz_hatV_unitCube_of_isBoxLipschitz`,
  `not_isBoxLipschitz_unitCubeLipCounterexampleModel`.

## Source correspondence

- Section III, `\eqref{eq:value-function-Vz-T}`–`\eqref{eq:z-dynamics}`:
  `MeanFieldModel.hatV`, `MeanFieldModel.IsHatVArgmin`, `MeanFieldModel.optDetPolicy`,
  `MeanFieldModel.detMeanFieldPath`, `MeanFieldModel.certaintyEquivMeanFieldPath`,
  `MeanFieldModel.certaintyEquivStrategy`.
- Section III, `\eqref{eq:value-function-Vm-T}`–`\eqref{eq:value-function-Vm}` and
  `[JalalCDC2014, Theorem 1]`:
  `MeanFieldModel.condExpNext`, `MeanFieldModel.mfsV`, `MeanFieldModel.optMFSPolicy`,
  `MeanFieldModel.optimalMFSStrategy`,
  `MeanFieldModel.IsPopulationRealization.optimalMFSCost_eq_integral_mfsV`,
  `MeanFieldModel.popOptimalMFSCost_eq_integral_mfsV`.
- Section III,  and Appendix B:
  `unitCubeLipCounterexampleModel`, `not_exists_lipschitz_hatV_unitCube_counterexample`,
  `MeanFieldModel.exists_lipschitz_hatV_discreteSimplex`, `MeanFieldModel.hatVLipConst`,
  `MeanFieldModel.IsBoxLipschitz`,
  `MeanFieldModel.exists_lipschitz_hatV_unitCube_of_isBoxLipschitz`.

## Formalization Notes

In `arXiv:2012.01020v1`,  asserts under
 (`IsMeanFieldLipschitz`, which imposes Lipschitz bounds on
`[0, 1]^X`) that `\hat{V}_t` is Lipschitz over the full unit cube
`\mathcal{I}(\mathcal{X}) = [0, 1]^{\mathcal{X}}` (`unitCube X`). In the inductive step `(e)` of
Appendix B, the inductive hypothesis for `\hat{V}_{t+1}`
is applied to `\hat{f}_t(z_1, \gamma_t)` and `\hat{f}_t(z_2, \gamma_t)`. While
`\hat{f}_t(\cdot, \gamma_t)` preserves `\Delta(\mathcal{X})` (`discreteSimplex X`), it does
not preserve `[0, 1]^X` when `\sum_{x} z(x) > 1` (`hatF_notMem_unitCube_counterexample`). On the
2-state, 2-step model `unitCubeLipCounterexampleModel`, `IsMeanFieldLipschitz` holds
(`isMeanFieldLipschitz_unitCubeLipCounterexampleModel`), yet `\hat{V}_0(z) =
(z_0 + z_1) \sqrt{\max(0, z_0 + z_1 - 1)}` fails to be Lipschitz on `unitCube (Fin 2)` near
`(1/2, 1/2)` (`not_exists_lipschitz_hatV_unitCube_counterexample`). Two sharp repaired versions
hold: `\hat{V}_k` is Lipschitz on `ProbabilityTheory.discreteSimplex X` under `IsMeanFieldLipschitz`
alone (`MeanFieldModel.exists_lipschitz_hatV_discreteSimplex`), and `\hat{V}_k` is Lipschitz on
`unitCube X` when `transProb` and `cost` are Lipschitz on every bounded nonnegative box `[0, R]^X`
(`MeanFieldModel.IsBoxLipschitz`,
`MeanFieldModel.exists_lipschitz_hatV_unitCube_of_isBoxLipschitz`).
-/

@[expose] public section

open MeasureTheory PaperLib

namespace Papers.arxiv_2012_01020

/-! ### Private Finite Infimum and Telescoping Helpers -/

private lemma bddBelow_range_of_finite {α : Type*} [Finite α] (f : α → ℝ) :
    BddBelow (Set.range f) :=
  (Set.finite_range f).bddBelow

private lemma exists_eq_ciInf_of_finite {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, f a = ⨅ x : α, f x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨a, le_antisymm (le_ciInf fun x ↦ ha x (Finset.mem_univ x))
    (ciInf_le (bddBelow_range_of_finite f) a)⟩

private lemma ciInf_le_of_finite {α : Type*} [Finite α] (f : α → ℝ) (a : α) :
    (⨅ x : α, f x) ≤ f a :=
  ciInf_le (bddBelow_range_of_finite f) a

private lemma le_ciInf_of_finite {α : Type*} [Nonempty α] (f : α → ℝ) {b : ℝ}
    (h : ∀ a, b ≤ f a) : b ≤ ⨅ x : α, f x :=
  le_ciInf h

private lemma abs_ciInf_sub_ciInf_le {α : Type*} [Finite α] [Nonempty α] (f g : α → ℝ)
    {B : ℝ} (h : ∀ a : α, |f a - g a| ≤ B) :
    |(⨅ a : α, f a) - (⨅ a : α, g a)| ≤ B := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite g
    have hfa := ciInf_le_of_finite f a
    have hab := (le_abs_self _).trans (h a)
    linarith
  · obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite f
    have hga := ciInf_le_of_finite g a
    have hab := (neg_le_abs _).trans (h a)
    linarith

private lemma fin_sum_castSucc_sub_succ {T : ℕ} (f : Fin (T + 1) → ℝ) :
    (∑ t : Fin T, (f t.castSucc - f t.succ)) = f 0 - f (Fin.last T) := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (m + 1) ↦ f k.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hsucc : ∀ t : Fin m, (t.castSucc).succ = (t.succ).castSucc := fun _ ↦ rfl
    simp_rw [hsucc]
    rw [hprev]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast]
    ring

/-! ### Deterministic Mean-Field Dynamic Program -/

section DeterministicDP

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Deterministic mean-field value function $\hat{V}_k(z)$ defined by backward dynamic programming
from terminal value $\hat{V}_{T+1}(z) = 0$ (`\eqref{eq:value-function-Vz-T}`,
`\eqref{eq:value-function-Vz}`). -/
noncomputable def MeanFieldModel.hatV (M : MeanFieldModel X U W T) :
    Fin (T + 1) → (X → ℝ) → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0)
    (fun t Vnext z ↦ ⨅ γ : X → U, (M.hatC t z γ + Vnext (M.hatF t z γ)))

lemma MeanFieldModel.hatV_def (M : MeanFieldModel X U W T) :
    M.hatV = Fin.reverseInduction (fun _ ↦ 0)
      (fun t Vnext z ↦ ⨅ γ : X → U, (M.hatC t z γ + Vnext (M.hatF t z γ))) := rfl

@[simp, grind =]
theorem MeanFieldModel.hatV_last (M : MeanFieldModel X U W T) (z : X → ℝ) :
    M.hatV (Fin.last T) z = 0 := by
  simp [MeanFieldModel.hatV]

@[simp, grind =]
theorem MeanFieldModel.hatV_castSucc (M : MeanFieldModel X U W T)
    (t : Fin T) (z : X → ℝ) :
    M.hatV t.castSucc z = ⨅ γ : X → U, (M.hatC t z γ + M.hatV t.succ (M.hatF t z γ)) := by
  simp [MeanFieldModel.hatV]

/-- For any coordinatewise nonnegative vector `z`, the deterministic value function `M.hatV k z` is
nonnegative. -/
theorem MeanFieldModel.hatV_nonneg (M : MeanFieldModel X U W T) [Nonempty U]
    {k : Fin (T + 1)} {z : X → ℝ} (hz : ∀ x, 0 ≤ z x) : 0 ≤ M.hatV k z := by
  induction k using Fin.reverseInduction generalizing z with
  | last => simp
  | cast t ih =>
    rw [M.hatV_castSucc]
    refine le_ciInf_of_finite _ fun γ ↦ add_nonneg ?_ (ih fun y ↦ ?_)
    · rw [M.hatC_def]
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hz x) (M.cost_nonneg t x (γ x) z)
    · rw [M.hatF_apply]
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hz x) (M.transProb_nonneg t y x (γ x) z)

/-- Bellman sub-optimality inequality for `M.hatV` at step `t` and any local control law
`γ : X → U`. -/
theorem MeanFieldModel.hatV_castSucc_le (M : MeanFieldModel X U W T)
    (t : Fin T) (z : X → ℝ) (γ : X → U) :
    M.hatV t.castSucc z ≤ M.hatC t z γ + M.hatV t.succ (M.hatF t z γ) := by
  rw [M.hatV_castSucc]
  exact ciInf_le_of_finite _ γ

/-- Predicate stating that local policy `γ : X → U` attains the minimum in the deterministic
Bellman equation `\eqref{eq:value-function-Vz}` at `(t, z)`. -/
def MeanFieldModel.IsHatVArgmin (M : MeanFieldModel X U W T)
    (t : Fin T) (z : X → ℝ) (γ : X → U) : Prop :=
  M.hatC t z γ + M.hatV t.succ (M.hatF t z γ) = M.hatV t.castSucc z

lemma MeanFieldModel.isHatVArgmin_def (M : MeanFieldModel X U W T)
    (t : Fin T) (z : X → ℝ) (γ : X → U) :
    M.IsHatVArgmin t z γ ↔
      M.hatC t z γ + M.hatV t.succ (M.hatF t z γ) = M.hatV t.castSucc z := Iff.rfl

/-- Characterization of `M.IsHatVArgmin t z γ` as pairwise optimality over all local policies
`γ' : X → U`. -/
theorem MeanFieldModel.isHatVArgmin_iff_forall_le (M : MeanFieldModel X U W T)
    (t : Fin T) (z : X → ℝ) (γ : X → U) :
    M.IsHatVArgmin t z γ ↔
      ∀ γ' : X → U, M.hatC t z γ + M.hatV t.succ (M.hatF t z γ) ≤
        M.hatC t z γ' + M.hatV t.succ (M.hatF t z γ') := by
  let _ : Nonempty (X → U) := ⟨γ⟩
  rw [M.isHatVArgmin_def]
  refine ⟨fun h γ' ↦ h ▸ M.hatV_castSucc_le t z γ',
    fun h ↦ le_antisymm ?_ (M.hatV_castSucc_le t z γ)⟩
  rw [M.hatV_castSucc]
  exact le_ciInf_of_finite _ h

/-- Since `X` and `U` are finite and `U` is nonempty, the deterministic Bellman equation admits a
minimizing local policy at every `(t, z)`. -/
theorem MeanFieldModel.exists_isHatVArgmin (M : MeanFieldModel X U W T) [Nonempty U]
    (t : Fin T) (z : X → ℝ) : ∃ γ : X → U, M.IsHatVArgmin t z γ := by
  simp only [MeanFieldModel.isHatVArgmin_def, MeanFieldModel.hatV_castSucc]
  exact exists_eq_ciInf_of_finite _

/-- Chosen deterministic Bellman minimizer $\psi_t(z) \in \arg\min_{\gamma} (\hat{c}_t(z, \gamma) +
\hat{V}_{t+1}(\hat{f}_t(z, \gamma)))$. -/
noncomputable def MeanFieldModel.optDetPolicy (M : MeanFieldModel X U W T) [Nonempty U]
    (t : Fin T) (z : X → ℝ) : X → U :=
  (M.exists_isHatVArgmin t z).choose

/-- `M.optDetPolicy t z` attains the minimum in the deterministic Bellman equation at `(t, z)`. -/
theorem MeanFieldModel.isHatVArgmin_optDetPolicy (M : MeanFieldModel X U W T) [Nonempty U]
    (t : Fin T) (z : X → ℝ) : M.IsHatVArgmin t z (M.optDetPolicy t z) :=
  (M.exists_isHatVArgmin t z).choose_spec

/-- Deterministic mean-field trajectory $z_0 = \mathbb{P}(x_1)$,
$z_{t+1} = \hat{f}_t(z_t, \gamma_t)$ induced by a decentralized strategy `γ`
(`\eqref{eq:z-dynamics}`). -/
noncomputable def MeanFieldModel.detMeanFieldPath (M : MeanFieldModel X U W T)
    (γ : DecentralizedStrategy X U T) : Fin (T + 1) → X → ℝ :=
  Fin.induction M.initLaw fun t z ↦ M.hatF t z (γ t)

lemma MeanFieldModel.detMeanFieldPath_def (M : MeanFieldModel X U W T)
    (γ : DecentralizedStrategy X U T) :
    M.detMeanFieldPath γ = Fin.induction M.initLaw fun t z ↦ M.hatF t z (γ t) := rfl

@[simp, grind =]
theorem MeanFieldModel.detMeanFieldPath_zero (M : MeanFieldModel X U W T)
    (γ : DecentralizedStrategy X U T) :
    M.detMeanFieldPath γ 0 = M.initLaw := by
  simp [MeanFieldModel.detMeanFieldPath]

@[simp, grind =]
theorem MeanFieldModel.detMeanFieldPath_succ (M : MeanFieldModel X U W T)
    (γ : DecentralizedStrategy X U T) (t : Fin T) :
    M.detMeanFieldPath γ t.succ = M.hatF t (M.detMeanFieldPath γ t.castSucc) (γ t) := by
  simp [MeanFieldModel.detMeanFieldPath]

/-- At every step `k`, `M.detMeanFieldPath γ k` belongs to `ProbabilityTheory.discreteSimplex X`. -/
theorem MeanFieldModel.detMeanFieldPath_mem_discreteSimplex (M : MeanFieldModel X U W T)
    (γ : DecentralizedStrategy X U T) (k : Fin (T + 1)) :
    M.detMeanFieldPath γ k ∈ ProbabilityTheory.discreteSimplex X := by
  induction k using Fin.induction with
  | zero => simpa using M.initLaw_mem_discreteSimplex
  | succ t ih => simpa using M.hatF_mem_discreteSimplex t ih (γ t)

/-- At every step `k`, `M.detMeanFieldPath γ k` belongs to `unitCube X`. -/
theorem MeanFieldModel.detMeanFieldPath_mem_unitCube (M : MeanFieldModel X U W T)
    (γ : DecentralizedStrategy X U T) (k : Fin (T + 1)) :
    M.detMeanFieldPath γ k ∈ unitCube X :=
  discreteSimplex_subset_unitCube (M.detMeanFieldPath_mem_discreteSimplex γ k)

/-- Dynamic programming lower bound: `M.hatV 0 M.initLaw` is at most the deterministic cumulative
cost along `M.detMeanFieldPath γ` for any decentralized strategy `γ`. -/
theorem MeanFieldModel.hatV_zero_le_sum_hatC (M : MeanFieldModel X U W T)
    (γ : DecentralizedStrategy X U T) :
    M.hatV 0 M.initLaw ≤ ∑ t : Fin T, M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t) := by
  let f : Fin (T + 1) → ℝ := fun k ↦ M.hatV k (M.detMeanFieldPath γ k)
  have htel : M.hatV 0 M.initLaw = ∑ t : Fin T, (f t.castSucc - f t.succ) := by
    have hs := fin_sum_castSucc_sub_succ f
    simp only [f, M.detMeanFieldPath_zero, M.hatV_last, sub_zero] at hs
    exact hs.symm
  rw [htel]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hle := M.hatV_castSucc_le t (M.detMeanFieldPath γ t.castSucc) (γ t)
  simp only [f, M.detMeanFieldPath_succ]
  linarith

/-- Dynamic programming verification identity: if `γ t` attains `M.IsHatVArgmin` along
`M.detMeanFieldPath γ` at every step `t`, then `M.hatV 0 M.initLaw` equals the deterministic
cumulative cost of `γ`. -/
theorem MeanFieldModel.hatV_zero_eq_sum_hatC (M : MeanFieldModel X U W T)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVArgmin t (M.detMeanFieldPath γ t.castSucc) (γ t)) :
    M.hatV 0 M.initLaw = ∑ t : Fin T, M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t) := by
  let f : Fin (T + 1) → ℝ := fun k ↦ M.hatV k (M.detMeanFieldPath γ k)
  have htel : M.hatV 0 M.initLaw = ∑ t : Fin T, (f t.castSucc - f t.succ) := by
    have hs := fin_sum_castSucc_sub_succ f
    simp only [f, M.detMeanFieldPath_zero, M.hatV_last, sub_zero] at hs
    exact hs.symm
  rw [htel]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have heq := (M.isHatVArgmin_def t (M.detMeanFieldPath γ t.castSucc) (γ t)).mp (hOpt t)
  simp only [f, M.detMeanFieldPath_succ]
  linarith

/-- Canonical offline deterministic mean-field trajectory $z_0 = \mathbb{P}(x_1)$,
$z_{t+1} = \hat{f}_t(z_t, \psi_t(z_t))$ driven by `M.optDetPolicy`
(`\eqref{eq:z-dynamics}`, `\eqref{eq:approximate-optimal-strategy}`). -/
noncomputable def MeanFieldModel.certaintyEquivMeanFieldPath
    (M : MeanFieldModel X U W T) [Nonempty U] : Fin (T + 1) → X → ℝ :=
  Fin.induction M.initLaw fun t z ↦ M.hatF t z (M.optDetPolicy t z)

lemma MeanFieldModel.certaintyEquivMeanFieldPath_def
    (M : MeanFieldModel X U W T) [Nonempty U] :
    M.certaintyEquivMeanFieldPath =
      Fin.induction M.initLaw fun t z ↦ M.hatF t z (M.optDetPolicy t z) := rfl

@[simp, grind =]
theorem MeanFieldModel.certaintyEquivMeanFieldPath_zero
    (M : MeanFieldModel X U W T) [Nonempty U] :
    M.certaintyEquivMeanFieldPath 0 = M.initLaw := by
  simp [MeanFieldModel.certaintyEquivMeanFieldPath]

@[simp, grind =]
theorem MeanFieldModel.certaintyEquivMeanFieldPath_succ
    (M : MeanFieldModel X U W T) [Nonempty U] (t : Fin T) :
    M.certaintyEquivMeanFieldPath t.succ =
      M.hatF t (M.certaintyEquivMeanFieldPath t.castSucc)
        (M.optDetPolicy t (M.certaintyEquivMeanFieldPath t.castSucc)) := by
  simp [MeanFieldModel.certaintyEquivMeanFieldPath]

/-- Canonical offline certainty-equivalence decentralized strategy
$g_t(x) = \psi_t(z_t)(x)$ (`\eqref{eq:approximate-optimal-strategy}`). -/
noncomputable def MeanFieldModel.certaintyEquivStrategy
    (M : MeanFieldModel X U W T) [Nonempty U] : DecentralizedStrategy X U T :=
  fun t ↦ M.optDetPolicy t (M.certaintyEquivMeanFieldPath t.castSucc)

lemma MeanFieldModel.certaintyEquivStrategy_def
    (M : MeanFieldModel X U W T) [Nonempty U] :
    M.certaintyEquivStrategy =
      fun t ↦ M.optDetPolicy t (M.certaintyEquivMeanFieldPath t.castSucc) := rfl

@[simp, grind =]
lemma MeanFieldModel.certaintyEquivStrategy_apply
    (M : MeanFieldModel X U W T) [Nonempty U] (t : Fin T) (x : X) :
    M.certaintyEquivStrategy t x =
      M.optDetPolicy t (M.certaintyEquivMeanFieldPath t.castSucc) x := rfl

/-- The deterministic mean-field path induced by `M.certaintyEquivStrategy` coincides with
`M.certaintyEquivMeanFieldPath`. -/
@[simp]
theorem MeanFieldModel.detMeanFieldPath_certaintyEquivStrategy
    (M : MeanFieldModel X U W T) [Nonempty U] :
    M.detMeanFieldPath M.certaintyEquivStrategy = M.certaintyEquivMeanFieldPath := by
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ t ih =>
    simp only [M.detMeanFieldPath_succ, M.certaintyEquivMeanFieldPath_succ]
    change M.hatF t (M.detMeanFieldPath M.certaintyEquivStrategy t.castSucc)
      (M.certaintyEquivStrategy t) = _
    rw [ih, M.certaintyEquivStrategy_def]

/-- `M.certaintyEquivStrategy` satisfies `M.IsHatVArgmin` along its deterministic mean-field
trajectory at every step `t`. -/
theorem MeanFieldModel.isHatVArgmin_certaintyEquivStrategy
    (M : MeanFieldModel X U W T) [Nonempty U] (t : Fin T) :
    M.IsHatVArgmin t (M.detMeanFieldPath M.certaintyEquivStrategy t.castSucc)
      (M.certaintyEquivStrategy t) := by
  rw [M.detMeanFieldPath_certaintyEquivStrategy, M.certaintyEquivStrategy_def]
  exact M.isHatVArgmin_optDetPolicy t (M.certaintyEquivMeanFieldPath t.castSucc)

end DeterministicDP

/-! ### Mean-Field Sharing Dynamic Program and Optimality Decomposition -/

section MeanFieldSharingDP

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- One-step conditional expectation operator
$\mathbb{E}[V_{t+1}(m_{t+1}) \mid m_t = m, \gamma_t = \gamma]$ over the `n`-agent empirical
simplex (`\eqref{eq:value-function-Vm}`). -/
noncomputable def MeanFieldModel.condExpNext (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U)
    (Vnext : (X → ℝ) → ℝ) : ℝ :=
  ∑ ys : Fin n → X,
    (∏ i : Fin n, M.transProb t (ys i) (canonStateVec hn hm i)
      (γ (canonStateVec hn hm i)) m) * Vnext (empiricalDist ys)

lemma MeanFieldModel.condExpNext_def (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U)
    (Vnext : (X → ℝ) → ℝ) :
    M.condExpNext hn t m hm γ Vnext = ∑ ys : Fin n → X,
      (∏ i : Fin n, M.transProb t (ys i) (canonStateVec hn hm i)
        (γ (canonStateVec hn hm i)) m) * Vnext (empiricalDist ys) := rfl

/-- Permutation invariance of the conditional expectation of `Vnext (empiricalDist ys)`: for any
population state vector `xs : Fin n → X` with `empiricalDist xs = m`, `M.condExpNext` agrees with
the product transition sum starting from `xs`. -/
theorem MeanFieldModel.condExpNext_eq_of_empiricalDist_eq (M : MeanFieldModel X U W T)
    {n : ℕ} (hn : 0 < n) (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n)
    {xs : Fin n → X} (hxs : empiricalDist xs = m) (γ : X → U) (Vnext : (X → ℝ) → ℝ) :
    M.condExpNext hn t m hm γ Vnext =
      ∑ ys : Fin n → X,
        (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ (xs i)) m) * Vnext (empiricalDist ys) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalDist_eq hn
    ((empiricalDist_canonStateVec hn hm).trans hxs.symm)
  let e : (Fin n → X) ≃ (Fin n → X) :=
    { toFun := fun ys ↦ ys ∘ σ.symm
      invFun := fun ys ↦ ys ∘ σ
      left_inv := fun ys ↦ by ext i; simp
      right_inv := fun ys ↦ by ext i; simp }
  rw [M.condExpNext_def, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ys _ ↦ ?_
  have hemp : empiricalDist (e ys) = empiricalDist ys := empiricalDist_comp_equiv ys σ.symm
  rw [hemp]
  congr 1
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcs : canonStateVec hn hm (σ i) = xs i := congr_fun hσ i
  simp [e, hcs]

/-- Product transition probabilities across `n` agents sum to `1` over `ys : Fin n → X`. -/
theorem MeanFieldModel.sum_prod_transProb_eq_one (M : MeanFieldModel X U W T) {n : ℕ}
    (t : Fin T) (xs : Fin n → X) (us : Fin n → U) (z : X → ℝ) :
    ∑ ys : Fin n → X, ∏ i : Fin n, M.transProb t (ys i) (xs i) (us i) z = 1 := by
  rw [← Fintype.prod_sum fun i y ↦ M.transProb t y (xs i) (us i) z]
  simp [M.sum_transProb]

@[simp]
theorem MeanFieldModel.condExpNext_const (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U) (c : ℝ) :
    M.condExpNext hn t m hm γ (fun _ ↦ c) = c := by
  rw [M.condExpNext_def, ← Finset.sum_mul, M.sum_prod_transProb_eq_one, one_mul]

/-- `M.condExpNext` preserves nonnegativity of functions on `empiricalSimplex X n`. -/
theorem MeanFieldModel.condExpNext_nonneg (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U)
    {Vnext : (X → ℝ) → ℝ} (hV : ∀ m' ∈ empiricalSimplex X n, 0 ≤ Vnext m') :
    0 ≤ M.condExpNext hn t m hm γ Vnext := by
  rw [M.condExpNext_def]
  refine Finset.sum_nonneg fun ys _ ↦ mul_nonneg ?_
    (hV (empiricalDist ys) (empiricalDist_mem_empiricalSimplex hn ys))
  exact Finset.prod_nonneg fun i _ ↦ M.transProb_nonneg t (ys i) _ _ m

/-- Deviation bound for `M.condExpNext` from a scalar constant `c` given a pointwise upper bound
`B` on `|Vnext m' - c|` over `empiricalSimplex X n`. -/
theorem MeanFieldModel.abs_condExpNext_sub_const_le (M : MeanFieldModel X U W T) {n : ℕ}
    (hn : 0 < n) (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U)
    (Vnext : (X → ℝ) → ℝ) (c : ℝ) {B : (X → ℝ) → ℝ}
    (hB : ∀ m' ∈ empiricalSimplex X n, |Vnext m' - c| ≤ B m') :
    |M.condExpNext hn t m hm γ Vnext - c| ≤ M.condExpNext hn t m hm γ B := by
  rw [← M.condExpNext_const hn t m hm γ c, M.condExpNext_def, M.condExpNext_def,
    ← Finset.sum_sub_distrib]
  let p : (Fin n → X) → ℝ := fun ys ↦
    ∏ i : Fin n, M.transProb t (ys i) (canonStateVec hn hm i) (γ (canonStateVec hn hm i)) m
  have hp : ∀ ys, 0 ≤ p ys := fun ys ↦
    Finset.prod_nonneg fun i _ ↦ M.transProb_nonneg t (ys i) _ _ m
  calc |∑ ys : Fin n → X, (p ys * Vnext (empiricalDist ys) - p ys * c)|
      ≤ ∑ ys : Fin n → X, |p ys * (Vnext (empiricalDist ys) - c)| := by
        simp_rw [← mul_sub]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ys : Fin n → X, p ys * |Vnext (empiricalDist ys) - c| :=
        Finset.sum_congr rfl fun ys _ ↦ by rw [abs_mul, abs_of_nonneg (hp ys)]
    _ ≤ ∑ ys : Fin n → X, p ys * B (empiricalDist ys) :=
        Finset.sum_le_sum fun ys _ ↦ mul_le_mul_of_nonneg_left
          (hB (empiricalDist ys) (empiricalDist_mem_empiricalSimplex hn ys)) (hp ys)

/-- Linearity of `M.condExpNext` in addition. -/
theorem MeanFieldModel.condExpNext_add (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U)
    (V₁ V₂ : (X → ℝ) → ℝ) :
    M.condExpNext hn t m hm γ (fun m' ↦ V₁ m' + V₂ m') =
      M.condExpNext hn t m hm γ V₁ + M.condExpNext hn t m hm γ V₂ := by
  simp only [MeanFieldModel.condExpNext_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `M.condExpNext` under scalar multiplication. -/
theorem MeanFieldModel.condExpNext_const_mul (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U)
    (a : ℝ) (Vnext : (X → ℝ) → ℝ) :
    M.condExpNext hn t m hm γ (fun m' ↦ a * Vnext m') =
      a * M.condExpNext hn t m hm γ Vnext := by
  rw [M.condExpNext_def, M.condExpNext_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-population mean-field sharing value function $V_k(m)$ defined on `empiricalSimplex X n`
by backward dynamic programming (`\eqref{eq:value-function-Vm-T}`, `\eqref{eq:value-function-Vm}`),
extended by `0` outside `empiricalSimplex X n`. -/
noncomputable def MeanFieldModel.mfsV (M : MeanFieldModel X U W T)
    {n : ℕ} (hn : 0 < n) : Fin (T + 1) → (X → ℝ) → ℝ := by
  classical
  exact Fin.reverseInduction (fun _ ↦ 0) fun t Vnext m ↦
    if hm : m ∈ empiricalSimplex X n then
      ⨅ γ : X → U, (M.hatC t m γ + M.condExpNext hn t m hm γ Vnext)
    else 0

@[simp, grind =]
theorem MeanFieldModel.mfsV_last (M : MeanFieldModel X U W T)
    {n : ℕ} (hn : 0 < n) (m : X → ℝ) :
    M.mfsV hn (Fin.last T) m = 0 := by
  simp [MeanFieldModel.mfsV]

/-- Bellman dynamic programming equation `\eqref{eq:value-function-Vm}` for `M.mfsV` on
`empiricalSimplex X n`. -/
theorem MeanFieldModel.mfsV_castSucc_of_mem (M : MeanFieldModel X U W T)
    {n : ℕ} (hn : 0 < n) (t : Fin T) {m : X → ℝ} (hm : m ∈ empiricalSimplex X n) :
    M.mfsV hn t.castSucc m =
      ⨅ γ : X → U, (M.hatC t m γ + M.condExpNext hn t m hm γ (M.mfsV hn t.succ)) := by
  rw [MeanFieldModel.mfsV, Fin.reverseInduction_castSucc,
    dite_eq_left_of_eq_true (eq_true hm)]
  rfl

/-- Bellman sub-optimality inequality for `M.mfsV` at `m ∈ empiricalSimplex X n` and any local
control law `γ : X → U`. -/
theorem MeanFieldModel.mfsV_castSucc_of_mem_le (M : MeanFieldModel X U W T)
    {n : ℕ} (hn : 0 < n) (t : Fin T) {m : X → ℝ} (hm : m ∈ empiricalSimplex X n) (γ : X → U) :
    M.mfsV hn t.castSucc m ≤
      M.hatC t m γ + M.condExpNext hn t m hm γ (M.mfsV hn t.succ) := by
  rw [M.mfsV_castSucc_of_mem hn t hm]
  exact ciInf_le_of_finite _ γ

/-- Pointwise comparison bound between `M.mfsV` and `M.hatV` at step `t.castSucc` from a uniform
bound across local policies `γ : X → U`. -/
theorem MeanFieldModel.abs_mfsV_sub_hatV_castSucc_le (M : MeanFieldModel X U W T) [Nonempty U]
    {n : ℕ} (hn : 0 < n) (t : Fin T) {m : X → ℝ} (hm : m ∈ empiricalSimplex X n)
    (z : X → ℝ) {B : ℝ}
    (hB : ∀ γ : X → U,
      |(M.hatC t m γ + M.condExpNext hn t m hm γ (M.mfsV hn t.succ)) -
        (M.hatC t z γ + M.hatV t.succ (M.hatF t z γ))| ≤ B) :
    |M.mfsV hn t.castSucc m - M.hatV t.castSucc z| ≤ B := by
  rw [M.mfsV_castSucc_of_mem hn t hm, M.hatV_castSucc]
  exact abs_ciInf_sub_ciInf_le _ _ hB

/-- Nonnegativity of the mean-field sharing value function `M.mfsV hn k m`. -/
theorem MeanFieldModel.mfsV_nonneg (M : MeanFieldModel X U W T) [Nonempty U]
    {n : ℕ} (hn : 0 < n) (k : Fin (T + 1)) (m : X → ℝ) :
    0 ≤ M.mfsV hn k m := by
  induction k using Fin.reverseInduction generalizing m with
  | last => simp
  | cast t ih =>
    by_cases hm : m ∈ empiricalSimplex X n
    · rw [M.mfsV_castSucc_of_mem hn t hm]
      refine le_ciInf_of_finite _ fun γ ↦ add_nonneg ?_
        (M.condExpNext_nonneg hn t m hm γ fun m' _ ↦ ih m')
      exact M.hatC_nonneg t
        (quantizedCube_subset_unitCube (empiricalSimplex_subset_quantizedCube hm)) γ
    · rw [MeanFieldModel.mfsV, Fin.reverseInduction_castSucc,
        dite_eq_right_of_eq_false (eq_false hm)]

/-- Existence of an optimal local mapping attaining the minimum in the MFS Bellman equation
`\eqref{eq:value-function-Vm}` at `(t, m)`. -/
theorem MeanFieldModel.exists_mfsV_argmin (M : MeanFieldModel X U W T) [Nonempty U]
    {n : ℕ} (hn : 0 < n) (t : Fin T) {m : X → ℝ} (hm : m ∈ empiricalSimplex X n) :
    ∃ γ : X → U,
      M.hatC t m γ + M.condExpNext hn t m hm γ (M.mfsV hn t.succ) = M.mfsV hn t.castSucc m := by
  rw [M.mfsV_castSucc_of_mem hn t hm]
  exact exists_eq_ciInf_of_finite _

/-- Chosen MFS Bellman-optimal local policy at `(t, m)`. -/
noncomputable def MeanFieldModel.optMFSPolicy (M : MeanFieldModel X U W T) [Nonempty U]
    {n : ℕ} (hn : 0 < n) (t : Fin T) (m : X → ℝ) : X → U := by
  classical
  exact if hm : m ∈ empiricalSimplex X n then
    (M.exists_mfsV_argmin hn t hm).choose
  else fun _ ↦ Classical.arbitrary U

/-- On `empiricalSimplex X n`, `M.optMFSPolicy hn t m` attains the minimum in the MFS Bellman
equation. -/
theorem MeanFieldModel.hatC_add_condExpNext_optMFSPolicy (M : MeanFieldModel X U W T)
    [Nonempty U] {n : ℕ} (hn : 0 < n) (t : Fin T) {m : X → ℝ}
    (hm : m ∈ empiricalSimplex X n) :
    M.hatC t m (M.optMFSPolicy hn t m) +
      M.condExpNext hn t m hm (M.optMFSPolicy hn t m) (M.mfsV hn t.succ) =
      M.mfsV hn t.castSucc m := by
  have hpol : M.optMFSPolicy hn t m = (M.exists_mfsV_argmin hn t hm).choose := by
    simp [MeanFieldModel.optMFSPolicy, hm]
  rw [hpol]
  exact (M.exists_mfsV_argmin hn t hm).choose_spec

/-- Globally optimal homogeneous mean-field sharing strategy synthesized by backward dynamic
programming (`[JalalCDC2014, Theorem 1]`). -/
noncomputable def MeanFieldModel.optimalMFSStrategy (M : MeanFieldModel X U W T) [Nonempty U]
    {n : ℕ} (hn : 0 < n) : MFSStrategy X U T :=
  fun t x m ↦ M.optMFSPolicy hn t m x

lemma MeanFieldModel.optimalMFSStrategy_def (M : MeanFieldModel X U W T) [Nonempty U]
    {n : ℕ} (hn : 0 < n) :
    M.optimalMFSStrategy hn = fun t x m ↦ M.optMFSPolicy hn t m x := rfl

@[simp, grind =]
lemma MeanFieldModel.optimalMFSStrategy_apply (M : MeanFieldModel X U W T) [Nonempty U]
    {n : ℕ} (hn : 0 < n) (t : Fin T) (x : X) (m : X → ℝ) :
    M.optimalMFSStrategy hn t x m = M.optMFSPolicy hn t m x := rfl

private lemma integral_mfsV_zero_eq_sum_diff
    {M : MeanFieldModel X U W T} {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (g : MFSStrategy X U T) :
    ∫ ω, M.mfsV hn 0 (empiricalDist (xInit ω)) ∂P =
      ∑ t : Fin T, ∑ xs : Fin n → X,
        P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
          (M.mfsV hn t.castSucc (empiricalDist xs) -
            M.condExpNext hn t (empiricalDist xs) (empiricalDist_mem_empiricalSimplex hn xs)
              (fun x ↦ g t x (empiricalDist xs)) (M.mfsV hn t.succ)) := by
  let E : Fin (T + 1) → ℝ := fun k ↦
    ∫ ω, M.mfsV hn k (empiricalDist (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k)) ∂P
  have hE0 : E 0 = ∫ ω, M.mfsV hn 0 (empiricalDist (xInit ω)) ∂P := by
    simp [E]
  have hElast : E (Fin.last T) = 0 := by
    simp [E]
  have htel : ∫ ω, M.mfsV hn 0 (empiricalDist (xInit ω)) ∂P =
      ∑ t : Fin T, (E t.castSucc - E t.succ) := by
    have hs := fin_sum_castSucc_sub_succ E
    rw [hE0, hElast, sub_zero] at hs
    exact hs.symm
  rw [htel]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcast : E t.castSucc = ∑ xs : Fin n → X,
      P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
        M.mfsV hn t.castSucc (empiricalDist xs) :=
    hReal.integral_comp_mfsStatePath_eq g t.castSucc
      (fun xs ↦ M.mfsV hn t.castSucc (empiricalDist xs))
  have hsucc : E t.succ = ∑ xs : Fin n → X,
      P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
        M.condExpNext hn t (empiricalDist xs) (empiricalDist_mem_empiricalSimplex hn xs)
          (fun x ↦ g t x (empiricalDist xs)) (M.mfsV hn t.succ) := by
    rw [show E t.succ = ∫ ω,
        (fun _ ys ↦ M.mfsV hn t.succ (empiricalDist ys))
          (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc)
          (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ) ∂P from rfl,
      hReal.integral_comp_mfsStatePath_pair_eq g t
        (fun _ ys ↦ M.mfsV hn t.succ (empiricalDist ys))]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    congr 1
    exact (M.condExpNext_eq_of_empiricalDist_eq hn t (empiricalDist xs)
      (empiricalDist_mem_empiricalSimplex hn xs) rfl
      (fun x ↦ g t x (empiricalDist xs)) (M.mfsV hn t.succ)).symm
  rw [hcast, hsucc, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun xs _ ↦ by ring

/-- Dynamic programming lower bound (`[JalalCDC2014, Theorem 1]`): under any population realization
`hReal` (`0 < n`), $\mathbb{E}[V_1(m_1)] \le J(\mathbf{g})$ for every homogeneous mean-field sharing
strategy `g`. -/
theorem MeanFieldModel.IsPopulationRealization.integral_mfsV_zero_le_expectedCost
    {M : MeanFieldModel X U W T} {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (g : MFSStrategy X U T) :
    ∫ ω, M.mfsV hn 0 (empiricalDist (xInit ω)) ∂P ≤ M.expectedCost P xInit noise g := by
  rw [integral_mfsV_zero_eq_sum_diff hReal hn g, hReal.expectedCost_eq_sum g]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun xs _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [M.teamStepCost_eq_hatC hn t xs (fun x ↦ g t x (empiricalDist xs))]
  have hle := M.mfsV_castSucc_of_mem_le hn t (empiricalDist_mem_empiricalSimplex hn xs)
    (fun x ↦ g t x (empiricalDist xs))
  linarith

/-- Verification identity (`[JalalCDC2014, Theorem 1]`): `M.optimalMFSStrategy hn` achieves expected
cost equal to $\mathbb{E}[V_1(m_1)]$. -/
theorem MeanFieldModel.IsPopulationRealization.expectedCost_optimalMFSStrategy
    {M : MeanFieldModel X U W T} [Nonempty U] {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n) :
    M.expectedCost P xInit noise (M.optimalMFSStrategy hn) =
      ∫ ω, M.mfsV hn 0 (empiricalDist (xInit ω)) ∂P := by
  let g := M.optimalMFSStrategy hn
  rw [integral_mfsV_zero_eq_sum_diff hReal hn g, hReal.expectedCost_eq_sum g]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun xs _ ↦ ?_
  congr 1
  rw [M.teamStepCost_eq_hatC hn t xs (fun x ↦ g t x (empiricalDist xs))]
  have hg : (fun x ↦ g t x (empiricalDist xs)) = M.optMFSPolicy hn t (empiricalDist xs) := rfl
  rw [hg]
  have heq := M.hatC_add_condExpNext_optMFSPolicy hn t (empiricalDist_mem_empiricalSimplex hn xs)
  linarith

/-- Dynamic programming optimality theorem (`[JalalCDC2014, Theorem 1]`, `final.tex` line 362): on
any population realization `hReal` (`0 < n`), the optimal MFS team cost $J^\ast$ equals
$\mathbb{E}[V_1(m_1)]$. -/
theorem MeanFieldModel.IsPopulationRealization.optimalMFSCost_eq_integral_mfsV
    {M : MeanFieldModel X U W T} [Nonempty U] {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n) :
    M.optimalMFSCost P xInit noise = ∫ ω, M.mfsV hn 0 (empiricalDist (xInit ω)) ∂P := by
  refine le_antisymm ?_ ?_
  · calc M.optimalMFSCost P xInit noise
        ≤ M.expectedCost P xInit noise (M.optimalMFSStrategy hn) :=
          M.optimalMFSCost_le_expectedCost P xInit noise (M.optimalMFSStrategy hn)
      _ = ∫ ω, M.mfsV hn 0 (empiricalDist (xInit ω)) ∂P :=
          hReal.expectedCost_optimalMFSStrategy hn
  · rw [M.optimalMFSCost_def]
    exact le_ciInf fun g ↦ hReal.integral_mfsV_zero_le_expectedCost hn g

/-- Specialization of `[JalalCDC2014, Theorem 1]` to the canonical population realization:
`M.popOptimalMFSCost n` equals the canonical expectation of `M.mfsV hn 0` at `canonicalInit`. -/
theorem MeanFieldModel.popOptimalMFSCost_eq_integral_mfsV
    (M : MeanFieldModel X U W T) [Nonempty U] {n : ℕ} (hn : 0 < n) :
    M.popOptimalMFSCost n =
      ∫ ω, M.mfsV hn 0 (empiricalDist (canonicalInit ω)) ∂(M.canonicalMeasure n) := by
  rw [M.popOptimalMFSCost_def]
  exact (M.isPopulationRealization_canonical n).optimalMFSCost_eq_integral_mfsV hn

/-- Expected cost of a decentralized strategy `γ` expressed as the sum of aggregate mean-field step
cost expectations (`\eqref{eq:hat j- hat v- 1}`). -/
theorem MeanFieldModel.IsPopulationRealization.decentralizedCost_eq_sum_integral_hatC
    {M : MeanFieldModel X U W T} {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (γ : DecentralizedStrategy X U T) :
    M.decentralizedCost P xInit noise γ = ∑ t : Fin T,
      ∫ ω, M.hatC t
        (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) ∂P := by
  let g := DecentralizedStrategy.toMFSStrategy γ
  rw [M.decentralizedCost_def, hReal.expectedCost_eq_sum g]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [MeanFieldModel.decentralizedMeanFieldPath_apply,
    MeanFieldModel.decentralizedStatePath_def]
  rw [hReal.integral_comp_mfsStatePath_eq g t.castSucc
    (fun xs ↦ M.hatC t (empiricalDist xs) (γ t))]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  congr 1
  simpa [g] using M.teamStepCost_eq_hatC hn t xs (γ t)

end MeanFieldSharingDP

/-! ### Value-Function Lipschitz Counterexample on `unitCube` and Sharp Repaired Regularity -/

/-- Two-state, two-step deterministic model witnessing that `IsMeanFieldLipschitz` on `unitCube`
does not imply Lipschitz continuity of `hatV` on `unitCube`: all
transitions move to state `0`, step `0` has zero cost, and step `1` has cost
$\sqrt{\max(0, z_0 - 1)}$, which vanishes identically on `unitCube (Fin 2)` yet has unbounded slope
above `z_0 = 1`. -/
noncomputable def unitCubeLipCounterexampleModel : MeanFieldModel (Fin 2) Unit Unit 2 where
  step _ _ _ _ _ := 0
  cost t _ _ z := if t = 0 then 0 else Real.sqrt (max 0 (z 0 - 1))
  initLaw _ := 1 / 2
  noiseLaw _ := ⟨Measure.dirac (), Measure.dirac.isProbabilityMeasure⟩
  measurableSet_step_eq _ _ _ _ y := by
    by_cases h : (0 : Fin 2) = y <;> simp [h]
  cost_nonneg t _ _ z := by
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht, Real.sqrt_nonneg]
  initLaw_nonneg _ := by norm_num
  sum_initLaw := by norm_num [Fin.sum_univ_two]

/-- `unitCubeLipCounterexampleModel` satisfies `IsMeanFieldLipschitz`. -/
theorem isMeanFieldLipschitz_unitCubeLipCounterexampleModel :
    unitCubeLipCounterexampleModel.IsMeanFieldLipschitz := by
  rw [MeanFieldModel.isMeanFieldLipschitz_def]
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro t y x u z₁ _ z₂ _
    have htr : unitCubeLipCounterexampleModel.transProb t y x u z₁ =
        unitCubeLipCounterexampleModel.transProb t y x u z₂ := by
      simp [MeanFieldModel.transProb_def, unitCubeLipCounterexampleModel]
    rw [htr, sub_self, abs_zero, one_mul]
    exact norm_nonneg _
  · intro t x u z₁ hz₁ z₂ hz₂
    have hc : ∀ z ∈ unitCube (Fin 2), unitCubeLipCounterexampleModel.cost t x u z = 0 := by
      intro z hz
      have hz0 : z 0 ≤ 1 := (mem_unitCube_iff.mp hz 0).2
      have hmax : max (0 : ℝ) (z 0 - 1) = 0 := max_eq_left (by linarith)
      simp [unitCubeLipCounterexampleModel, hmax]
    rw [hc z₁ hz₁, hc z₂ hz₂, sub_self, abs_zero, one_mul]
    exact norm_nonneg _

private lemma unitCubeLipCounterexample_transProb (t : Fin 2) (y x : Fin 2) (u : Unit)
    (z : Fin 2 → ℝ) :
    unitCubeLipCounterexampleModel.transProb t y x u z = if y = 0 then 1 else 0 := by
  rw [MeanFieldModel.transProb_def]
  by_cases hy : y = 0
  · subst hy
    have hset : {w : Unit | unitCubeLipCounterexampleModel.step t x u w z = 0} = Set.univ := by
      ext w; simp [unitCubeLipCounterexampleModel]
    simp [hset]
  · have hset : {w : Unit | unitCubeLipCounterexampleModel.step t x u w z = y} = ∅ := by
      ext w; simp [unitCubeLipCounterexampleModel, Ne.symm hy]
    simp [hy, hset]

private lemma unitCubeLipCounterexample_hatF_apply (t : Fin 2) (z : Fin 2 → ℝ)
    (γ : Fin 2 → Unit) (y : Fin 2) :
    unitCubeLipCounterexampleModel.hatF t z γ y = if y = 0 then z 0 + z 1 else 0 := by
  rw [MeanFieldModel.hatF_apply, Fin.sum_univ_two,
    unitCubeLipCounterexample_transProb, unitCubeLipCounterexample_transProb]
  by_cases hy : y = 0 <;> simp [hy]

/-- Failure of `unitCube` invariance for `hatF`: `(1, 1) ∈ unitCube (Fin 2)`, whereas
`unitCubeLipCounterexampleModel.hatF 0 (1, 1) γ = (2, 0) ∉ unitCube (Fin 2)`. -/
theorem hatF_notMem_unitCube_counterexample :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ unitCube (Fin 2) ∧
      unitCubeLipCounterexampleModel.hatF 0 (fun _ ↦ 1) (fun _ ↦ ()) ∉ unitCube (Fin 2) := by
  refine ⟨by simp, fun hmem ↦ ?_⟩
  have hle := (mem_unitCube_iff.mp hmem 0).2
  rw [unitCubeLipCounterexample_hatF_apply] at hle
  norm_num at hle

private lemma unitCubeLipCounterexample_hatV_zero (z : Fin 2 → ℝ) :
    unitCubeLipCounterexampleModel.hatV 0 z =
      (z 0 + z 1) * Real.sqrt (max 0 (z 0 + z 1 - 1)) := by
  let M := unitCubeLipCounterexampleModel
  have huniq : ∀ γ : Fin 2 → Unit, γ = fun _ ↦ () := fun γ ↦ funext fun _ ↦ Subsingleton.elim _ _
  have hV1 : ∀ w : Fin 2 → ℝ, M.hatV 1 w = (w 0 + w 1) * Real.sqrt (max 0 (w 0 - 1)) := fun w ↦ by
    have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
    have h2 : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [h1, M.hatV_castSucc, h2]
    simp only [M.hatV_last, add_zero]
    have hconst : (fun γ : Fin 2 → Unit ↦ M.hatC 1 w γ) =
        fun _ ↦ M.hatC 1 w (fun _ ↦ ()) := funext fun γ ↦ by rw [huniq γ]
    rw [hconst, ciInf_const, M.hatC_def, Fin.sum_univ_two]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [M, unitCubeLipCounterexampleModel, hne, ↓reduceIte]
    ring
  have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have hs0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  rw [h0, M.hatV_castSucc, hs0]
  have hC0 : ∀ γ : Fin 2 → Unit, M.hatC 0 z γ = 0 := fun γ ↦ by
    rw [M.hatC_def, Fin.sum_univ_two]
    simp [M, unitCubeLipCounterexampleModel]
  have hconst : (fun γ : Fin 2 → Unit ↦ M.hatC 0 z γ + M.hatV 1 (M.hatF 0 z γ)) =
      fun _ ↦ M.hatV 1 (M.hatF 0 z (fun _ ↦ ())) :=
    funext fun γ ↦ by rw [hC0 γ, zero_add, huniq γ]
  rw [hconst, ciInf_const, hV1]
  have hf0 : M.hatF 0 z (fun _ ↦ ()) 0 = z 0 + z 1 := by
    rw [unitCubeLipCounterexample_hatF_apply]
    simp
  have hf1 : M.hatF 0 z (fun _ ↦ ()) 1 = 0 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [unitCubeLipCounterexample_hatF_apply]
    simp [hne]
  rw [hf0, hf1, add_zero]

/-- Counterexample to the literal `unitCube` statement of : although
`unitCubeLipCounterexampleModel` satisfies `IsMeanFieldLipschitz`, `hatV 0` is not Lipschitz on
`unitCube (Fin 2)` for any real constant `K`. -/
theorem not_exists_lipschitz_hatV_unitCube_counterexample :
    ¬ ∃ K : ℝ, ∀ z₁ ∈ unitCube (Fin 2), ∀ z₂ ∈ unitCube (Fin 2),
      |unitCubeLipCounterexampleModel.hatV 0 z₁ -
        unitCubeLipCounterexampleModel.hatV 0 z₂| ≤ K * ‖z₁ - z₂‖ := by
  rintro ⟨K, hK⟩
  let ε : ℝ := 1 / (2 + 4 * K ^ 2)
  have hden : 2 ≤ 2 + 4 * K ^ 2 := by nlinarith [sq_nonneg K]
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 2 := by
    dsimp [ε]
    exact one_div_le_one_div_of_le (by positivity) hden
  let z₁ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let z₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 + ε else 1 / 2
  have hz₁ : z₁ ∈ unitCube (Fin 2) := mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hz₂ : z₂ ∈ unitCube (Fin 2) := mem_unitCube_iff.mpr fun i ↦ by
    by_cases hi : i = 0 <;> simp only [z₂, hi, ↓reduceIte, Set.mem_Icc]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, by norm_num⟩
  have hnorm : ‖z₁ - z₂‖ ≤ ε := by
    rw [pi_norm_le_iff_of_nonneg hε_pos.le]
    intro i
    by_cases hi : i = 0
    · simp only [z₁, z₂, hi, ↓reduceIte, Pi.sub_apply, Real.norm_eq_abs]
      have hsub : (1 : ℝ) / 2 - (1 / 2 + ε) = -ε := by ring
      rw [hsub, abs_neg, abs_of_pos hε_pos]
    · simp [z₁, z₂, hi, hε_pos.le]
  have hv1 : unitCubeLipCounterexampleModel.hatV 0 z₁ = 0 := by
    rw [unitCubeLipCounterexample_hatV_zero]
    have hsum : z₁ 0 + z₁ 1 = 1 := by simp only [z₁]; norm_num
    rw [hsum, sub_self, max_self, Real.sqrt_zero, mul_zero]
  have hv2 : unitCubeLipCounterexampleModel.hatV 0 z₂ = (1 + ε) * Real.sqrt ε := by
    rw [unitCubeLipCounterexample_hatV_zero]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hsum : z₂ 0 + z₂ 1 = 1 + ε := by simp [z₂, hne]; ring
    rw [hsum, show (1 + ε - 1 : ℝ) = ε by ring, max_eq_right hε_pos.le]
  have hlip := hK z₁ hz₁ z₂ hz₂
  rw [hv1, hv2, zero_sub, abs_neg, abs_of_pos (by positivity)] at hlip
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsqrt_le : Real.sqrt ε ≤ K * ‖z₁ - z₂‖ := by nlinarith
  have hK_nonneg : 0 ≤ K := by
    by_contra hKneg
    push Not at hKneg
    have hnonpos : K * ‖z₁ - z₂‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hKneg.le (norm_nonneg _)
    linarith
  have hle_Kε : Real.sqrt ε ≤ K * ε :=
    hsqrt_le.trans (mul_le_mul_of_nonneg_left hnorm hK_nonneg)
  have hsq : ε ≤ K ^ 2 * ε ^ 2 := by
    have hmul := mul_self_le_mul_self hsqrt_pos.le hle_Kε
    nlinarith [Real.mul_self_sqrt hε_pos.le]
  have h1le : 1 ≤ K ^ 2 * ε := by nlinarith
  have hε_eq : (2 + 4 * K ^ 2) * ε = 1 := by
    dsimp [ε]
    field_simp
  nlinarith [sq_nonneg K]

section ValueLipschitz

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Repaired  on `ProbabilityTheory.discreteSimplex X`: under
`M.IsMeanFieldLipschitz`, `M.hatV k` is Lipschitz on `discreteSimplex X` at every time index
`k : Fin (T + 1)`. -/
theorem MeanFieldModel.exists_lipschitz_hatV_discreteSimplex
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) :
    ∃ K : Fin (T + 1) → ℝ, (∀ k, 0 < K k) ∧
      ∀ (k : Fin (T + 1)),
        ∀ z₁ ∈ ProbabilityTheory.discreteSimplex X,
        ∀ z₂ ∈ ProbabilityTheory.discreteSimplex X,
          |M.hatV k z₁ - M.hatV k z₂| ≤ K k * ‖z₁ - z₂‖ := by
  let K : Fin (T + 1) → ℝ := Fin.reverseInduction (motive := fun _ ↦ ℝ) 1
    (fun t Kt1 ↦ M.hatCLipConst hLip t + Kt1 * M.hatFLipConst hLip t)
  have hK_last : K (Fin.last T) = 1 := by simp [K]
  have hK_cast : ∀ t : Fin T,
      K t.castSucc = M.hatCLipConst hLip t + K t.succ * M.hatFLipConst hLip t := fun t ↦ by
    simp [K]
  have hK_pos : ∀ k : Fin (T + 1), 0 < K k := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last => rw [hK_last]; exact zero_lt_one
    | cast t ih =>
      rw [hK_cast]
      have := M.hatCLipConst_pos hLip t
      have := M.hatFLipConst_pos hLip t
      positivity
  refine ⟨K, hK_pos, fun k ↦ ?_⟩
  induction k using Fin.reverseInduction with
  | last =>
    intro z₁ _ z₂ _
    rw [M.hatV_last, M.hatV_last, sub_self, abs_zero, hK_last, one_mul]
    exact norm_nonneg _
  | cast t ih =>
    intro z₁ hz₁ z₂ hz₂
    rw [M.hatV_castSucc, M.hatV_castSucc, hK_cast]
    refine abs_ciInf_sub_ciInf_le _ _ fun γ ↦ ?_
    have hz₁_cube : z₁ ∈ unitCube X := discreteSimplex_subset_unitCube hz₁
    have hz₂_cube : z₂ ∈ unitCube X := discreteSimplex_subset_unitCube hz₂
    have hc := M.abs_hatC_sub_le hLip t γ hz₁_cube hz₂_cube
    have hf := M.norm_hatF_sub_le hLip t γ hz₁_cube hz₂_cube
    have hv := ih (M.hatF t z₁ γ) (M.hatF_mem_discreteSimplex t hz₁ γ)
      (M.hatF t z₂ γ) (M.hatF_mem_discreteSimplex t hz₂ γ)
    have hv_bound : |M.hatV t.succ (M.hatF t z₁ γ) - M.hatV t.succ (M.hatF t z₂ γ)| ≤
        K t.succ * (M.hatFLipConst hLip t * ‖z₁ - z₂‖) :=
      hv.trans (mul_le_mul_of_nonneg_left hf (hK_pos t.succ).le)
    calc |(M.hatC t z₁ γ + M.hatV t.succ (M.hatF t z₁ γ)) -
            (M.hatC t z₂ γ + M.hatV t.succ (M.hatF t z₂ γ))|
        = |(M.hatC t z₁ γ - M.hatC t z₂ γ) +
            (M.hatV t.succ (M.hatF t z₁ γ) - M.hatV t.succ (M.hatF t z₂ γ))| := by ring_nf
      _ ≤ |M.hatC t z₁ γ - M.hatC t z₂ γ| +
            |M.hatV t.succ (M.hatF t z₁ γ) - M.hatV t.succ (M.hatF t z₂ γ)| := abs_add_le _ _
      _ ≤ M.hatCLipConst hLip t * ‖z₁ - z₂‖ +
            K t.succ * (M.hatFLipConst hLip t * ‖z₁ - z₂‖) := add_le_add hc hv_bound
      _ = (M.hatCLipConst hLip t + K t.succ * M.hatFLipConst hLip t) * ‖z₁ - z₂‖ := by ring

/-- Chosen positive Lipschitz constant $K_k$ for `M.hatV k` over
`ProbabilityTheory.discreteSimplex X` under `M.IsMeanFieldLipschitz`. -/
noncomputable def MeanFieldModel.hatVLipConst (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) : Fin (T + 1) → ℝ :=
  (M.exists_lipschitz_hatV_discreteSimplex hLip).choose

/-- `M.hatVLipConst hLip k` is strictly positive for every `k : Fin (T + 1)`. -/
theorem MeanFieldModel.hatVLipConst_pos (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) (k : Fin (T + 1)) :
    0 < M.hatVLipConst hLip k :=
  (M.exists_lipschitz_hatV_discreteSimplex hLip).choose_spec.1 k

/-- Lipschitz bound on `M.hatV k` over `ProbabilityTheory.discreteSimplex X` with constant
`M.hatVLipConst hLip k`. -/
theorem MeanFieldModel.abs_hatV_sub_le_of_mem_discreteSimplex
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    (k : Fin (T + 1)) {z₁ z₂ : X → ℝ}
    (hz₁ : z₁ ∈ ProbabilityTheory.discreteSimplex X)
    (hz₂ : z₂ ∈ ProbabilityTheory.discreteSimplex X) :
    |M.hatV k z₁ - M.hatV k z₂| ≤ M.hatVLipConst hLip k * ‖z₁ - z₂‖ :=
  (M.exists_lipschitz_hatV_discreteSimplex hLip).choose_spec.2 k z₁ hz₁ z₂ hz₂

/-- Box-Lipschitz regularity of `M.transProb` and `M.cost` on every bounded nonnegative cube
`[0, R]^X` (`1 ≤ R`), satisfied by all polynomial and locally Lipschitz mean-field couplings. -/
def MeanFieldModel.IsBoxLipschitz (M : MeanFieldModel X U W T) : Prop :=
  ∀ R : ℝ, 1 ≤ R →
    ∃ K₁ K₂ : Fin T → ℝ,
      (∀ t, 0 < K₁ t) ∧ (∀ t, 0 < K₂ t) ∧
      (∀ t y x u, ∀ z₁ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
        ∀ z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
          |M.transProb t y x u z₁ - M.transProb t y x u z₂| ≤ K₁ t * ‖z₁ - z₂‖) ∧
      (∀ t x u, ∀ z₁ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
        ∀ z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
          |M.cost t x u z₁ - M.cost t x u z₂| ≤ K₂ t * ‖z₁ - z₂‖)

lemma MeanFieldModel.isBoxLipschitz_def (M : MeanFieldModel X U W T) :
    M.IsBoxLipschitz ↔
      ∀ R : ℝ, 1 ≤ R →
        ∃ K₁ K₂ : Fin T → ℝ,
          (∀ t, 0 < K₁ t) ∧ (∀ t, 0 < K₂ t) ∧
          (∀ t y x u, ∀ z₁ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
            ∀ z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
              |M.transProb t y x u z₁ - M.transProb t y x u z₂| ≤ K₁ t * ‖z₁ - z₂‖) ∧
          (∀ t x u, ∀ z₁ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
            ∀ z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
              |M.cost t x u z₁ - M.cost t x u z₂| ≤ K₂ t * ‖z₁ - z₂‖) := Iff.rfl

/-- `IsBoxLipschitz` implies `IsMeanFieldLipschitz` (by specializing to `R = 1`). -/
theorem MeanFieldModel.IsBoxLipschitz.isMeanFieldLipschitz {M : MeanFieldModel X U W T}
    (hBox : M.IsBoxLipschitz) : M.IsMeanFieldLipschitz := by
  rw [M.isMeanFieldLipschitz_def, unitCube_def]
  exact hBox 1 le_rfl

private lemma sum_mul_sub_le_of_box {R : ℝ} (hR : 1 ≤ R)
    {z₁ z₂ : X → ℝ} (hz₂ : z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R))
    {φ₁ φ₂ : X → ℝ} {B L : ℝ} (hB : ∀ x, 0 ≤ φ₁ x ∧ φ₁ x ≤ B)
    (hL : ∀ x, |φ₁ x - φ₂ x| ≤ L * ‖z₁ - z₂‖) :
    |∑ x : X, z₁ x * φ₁ x - ∑ x : X, z₂ x * φ₂ x| ≤
      ((Fintype.card X : ℝ) * (B + R * L) + 1) * ‖z₁ - z₂‖ := by
  rw [← Finset.sum_sub_distrib]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hterm : ∀ x : X, |z₁ x * φ₁ x - z₂ x * φ₂ x| ≤ (B + R * L) * ‖z₁ - z₂‖ := fun x ↦ by
    have hsplit : z₁ x * φ₁ x - z₂ x * φ₂ x =
        (z₁ x - z₂ x) * φ₁ x + z₂ x * (φ₁ x - φ₂ x) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hx_norm : |z₁ x - z₂ x| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) x
    have hφ1 : |φ₁ x| ≤ B := by rw [abs_of_nonneg (hB x).1]; exact (hB x).2
    have hz2_le : |z₂ x| ≤ R := by rw [abs_of_nonneg (hz₂.1 x)]; exact hz₂.2 x
    have hp1 := mul_le_mul hx_norm hφ1 (abs_nonneg _) (norm_nonneg _)
    have hp2 := mul_le_mul hz2_le (hL x) (abs_nonneg _) hR0
    linarith
  calc |∑ x : X, (z₁ x * φ₁ x - z₂ x * φ₂ x)|
      ≤ ∑ x : X, |z₁ x * φ₁ x - z₂ x * φ₂ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : X, (B + R * L) * ‖z₁ - z₂‖ := Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (Fintype.card X : ℝ) * ((B + R * L) * ‖z₁ - z₂‖) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card X : ℝ) * (B + R * L) + 1) * ‖z₁ - z₂‖ := by
        have := norm_nonneg (z₁ - z₂)
        nlinarith

private lemma exists_lipschitz_hatF_hatC_of_box (M : MeanFieldModel X U W T)
    (hBox : M.IsBoxLipschitz) {R : ℝ} (hR : 1 ≤ R) (t : Fin T) :
    ∃ K₃ K₄ : ℝ, 0 < K₃ ∧ 0 < K₄ ∧
      (∀ (γ : X → U), ∀ z₁ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
        ∀ z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
          ‖M.hatF t z₁ γ - M.hatF t z₂ γ‖ ≤ K₃ * ‖z₁ - z₂‖) ∧
      (∀ (γ : X → U), ∀ z₁ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
        ∀ z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
          |M.hatC t z₁ γ - M.hatC t z₂ γ| ≤ K₄ * ‖z₁ - z₂‖) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hLipP, hLipC⟩ := hBox R hR
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let C₀ : ℝ := ∑ x : X, ∑ u : U, M.cost t x u 0
  have hC₀_nonneg : 0 ≤ C₀ :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun u _ ↦ M.cost_nonneg t x u 0
  have h0_mem : (0 : X → ℝ) ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R) :=
    ⟨le_rfl, fun _ ↦ hR0⟩
  have hcost_le : ∀ x u, ∀ z ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
      M.cost t x u z ≤ C₀ + K₂ t * R := fun x u z hz ↦ by
    have h0le : M.cost t x u 0 ≤ C₀ :=
      (Finset.single_le_sum (fun u' _ ↦ M.cost_nonneg t x u' 0) (Finset.mem_univ u)).trans
        (Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun u' _ ↦ M.cost_nonneg t x' u' 0)
          (Finset.mem_univ x))
    have hnorm_z : ‖z‖ ≤ R := by
      rw [pi_norm_le_iff_of_nonneg hR0]
      intro x'
      rw [Real.norm_eq_abs, abs_of_nonneg (hz.1 x')]
      exact hz.2 x'
    have hdiff := hLipC t x u z hz 0 h0_mem
    rw [sub_zero] at hdiff
    have hle1 := (le_abs_self _).trans
      (hdiff.trans (mul_le_mul_of_nonneg_left hnorm_z (hK₂ t).le))
    linarith
  have hK₁t := hK₁ t
  have hK₂t := hK₂ t
  refine ⟨(Fintype.card X : ℝ) * (1 + R * K₁ t) + 1,
    (Fintype.card X : ℝ) * (C₀ + K₂ t * R + R * K₂ t) + 1,
    by positivity, by positivity, fun γ z₁ hz₁ z₂ hz₂ ↦ ?_, fun γ z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro y
    rw [Pi.sub_apply, Real.norm_eq_abs, M.hatF_apply, M.hatF_apply]
    exact sum_mul_sub_le_of_box hR hz₂
      (fun x ↦ ⟨M.transProb_nonneg t y x (γ x) z₁, M.transProb_le_one t y x (γ x) z₁⟩)
      (fun x ↦ hLipP t y x (γ x) z₁ hz₁ z₂ hz₂)
  · exact sum_mul_sub_le_of_box hR hz₂
      (fun x ↦ ⟨M.cost_nonneg t x (γ x) z₁, hcost_le x (γ x) z₁ hz₁⟩)
      (fun x ↦ hLipC t x (γ x) z₁ hz₁ z₂ hz₂)

/-- Repaired  on `unitCube X`: under `M.IsBoxLipschitz`, `M.hatV k` is
Lipschitz over `unitCube X` at every time index `k : Fin (T + 1)`. -/
theorem MeanFieldModel.exists_lipschitz_hatV_unitCube_of_isBoxLipschitz
    (M : MeanFieldModel X U W T) [Nonempty U] (hBox : M.IsBoxLipschitz) :
    ∃ K : Fin (T + 1) → ℝ, (∀ k, 0 < K k) ∧
      ∀ (k : Fin (T + 1)),
        ∀ z₁ ∈ unitCube X, ∀ z₂ ∈ unitCube X,
          |M.hatV k z₁ - M.hatV k z₂| ≤ K k * ‖z₁ - z₂‖ := by
  have hbox_all : ∀ (k : Fin (T + 1)) {R : ℝ}, 1 ≤ R →
      ∃ K : ℝ, 0 < K ∧
        ∀ z₁ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
        ∀ z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
          |M.hatV k z₁ - M.hatV k z₂| ≤ K * ‖z₁ - z₂‖ := by
    intro k
    induction k using Fin.reverseInduction with
    | last =>
      intro R _
      refine ⟨1, zero_lt_one, fun z₁ _ z₂ _ ↦ ?_⟩
      rw [M.hatV_last, M.hatV_last, sub_self, abs_zero, one_mul]
      exact norm_nonneg _
    | cast t ih =>
      intro R hR
      obtain ⟨K₃, K₄, hK₃, hK₄, hLipF, hLipC⟩ := exists_lipschitz_hatF_hatC_of_box M hBox hR t
      let R' : ℝ := max 1 (Fintype.card X : ℝ) * R
      have hR' : 1 ≤ R' := by
        have hm1 : (1 : ℝ) ≤ max 1 (Fintype.card X : ℝ) := le_max_left _ _
        nlinarith
      obtain ⟨Knext, hKnext, hLipV⟩ := ih hR'
      have hmap : ∀ (γ : X → U), ∀ z ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R),
          M.hatF t z γ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R') := fun γ z hz ↦ by
        refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
        · rw [Pi.zero_apply, M.hatF_apply]
          exact Finset.sum_nonneg fun x _ ↦
            mul_nonneg (hz.1 x) (M.transProb_nonneg t y x (γ x) z)
        · rw [M.hatF_apply]
          calc ∑ x : X, z x * M.transProb t y x (γ x) z
              ≤ ∑ _x : X, R * 1 := Finset.sum_le_sum fun x _ ↦
                mul_le_mul (hz.2 x) (M.transProb_le_one t y x (γ x) z)
                  (M.transProb_nonneg t y x (γ x) z) (zero_le_one.trans hR)
            _ = (Fintype.card X : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ R' := mul_le_mul_of_nonneg_right (le_max_right 1 _) (zero_le_one.trans hR)
      refine ⟨K₄ + Knext * K₃, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      rw [M.hatV_castSucc, M.hatV_castSucc]
      refine abs_ciInf_sub_ciInf_le _ _ fun γ ↦ ?_
      have hc := hLipC γ z₁ hz₁ z₂ hz₂
      have hf := hLipF γ z₁ hz₁ z₂ hz₂
      have hv := hLipV (M.hatF t z₁ γ) (hmap γ z₁ hz₁) (M.hatF t z₂ γ) (hmap γ z₂ hz₂)
      have hv_bound : |M.hatV t.succ (M.hatF t z₁ γ) - M.hatV t.succ (M.hatF t z₂ γ)| ≤
          Knext * (K₃ * ‖z₁ - z₂‖) :=
        hv.trans (mul_le_mul_of_nonneg_left hf hKnext.le)
      calc |(M.hatC t z₁ γ + M.hatV t.succ (M.hatF t z₁ γ)) -
              (M.hatC t z₂ γ + M.hatV t.succ (M.hatF t z₂ γ))|
          = |(M.hatC t z₁ γ - M.hatC t z₂ γ) +
              (M.hatV t.succ (M.hatF t z₁ γ) - M.hatV t.succ (M.hatF t z₂ γ))| := by ring_nf
        _ ≤ |M.hatC t z₁ γ - M.hatC t z₂ γ| +
              |M.hatV t.succ (M.hatF t z₁ γ) - M.hatV t.succ (M.hatF t z₂ γ)| := abs_add_le _ _
        _ ≤ K₄ * ‖z₁ - z₂‖ + Knext * (K₃ * ‖z₁ - z₂‖) := add_le_add hc hv_bound
        _ = (K₄ + Knext * K₃) * ‖z₁ - z₂‖ := by ring
  choose K hK_pos hK_lip using fun k ↦ hbox_all k (R := 1) le_rfl
  refine ⟨K, hK_pos, fun k z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [unitCube_def] at hz₁ hz₂
  exact hK_lip k z₁ hz₁ z₂ hz₂

end ValueLipschitz

/-- `unitCubeLipCounterexampleModel` does not satisfy `IsBoxLipschitz`, confirming that
`IsBoxLipschitz` is strictly stronger than `IsMeanFieldLipschitz`. -/
theorem not_isBoxLipschitz_unitCubeLipCounterexampleModel :
    ¬ unitCubeLipCounterexampleModel.IsBoxLipschitz := fun hBox ↦ by
  obtain ⟨K, _, hLip⟩ :=
    unitCubeLipCounterexampleModel.exists_lipschitz_hatV_unitCube_of_isBoxLipschitz hBox
  exact not_exists_lipschitz_hatV_unitCube_counterexample ⟨K 0, hLip 0⟩

end Papers.arxiv_2012_01020
