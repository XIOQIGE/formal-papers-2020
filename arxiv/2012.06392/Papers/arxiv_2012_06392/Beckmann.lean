module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Sohet, Yezekael Hayel, Olivier
   Beaude, Alban Jeandin, "Hierarchical coupled driving-and-charging model of electric vehicles,
   stations and grid operators", arXiv:2012.06392 (v2), https://arxiv.org/abs/2012.06392, DOI:
   https://doi.org/10.1109/TSG.2021.3107896. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06392.Model
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beckmann Potential, Variational Inequality Equivalence, and Wardrop Equilibrium Properties

This module formalizes the variational inequality characterization of Wardrop equilibria (Smith's
equivalence), the Bureau of Public Roads (BPR) antiderivative and its Fundamental Theorem of
Calculus identity, the repaired and printed Beckmann potentials for the coupled routing-charging
game, Proposition 1 (equivalence between local/global minima of the Beckmann potential and Wardrop
equilibria, together with existence), and Proposition 2 (uniqueness of equilibrium arc flows, arc
congestion delays, Locational Marginal Prices, and—for strictly positive price multipliers—CSO hub
charging needs).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_06392

section Helpers

private theorem continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {S : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem convexOn_finset_sum_real {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {S : Set E} (hS : Convex ℝ S) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasDerivWithinAt_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {S : Set ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) S x) :
    HasDerivWithinAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) S x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivWithinAt_const]
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasDerivAt_affine_zero (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)

private theorem inner_euclidean_eq_sum {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) :
    inner ℝ u v = ∑ k : ι, u k * v k := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private theorem mul_sub_nonneg_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (u - v) * (f u - f v) := by
  rcases le_total u v with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hf hu hv h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf hv hu h))

private theorem eq_of_mul_sub_eq_zero_of_strictMonoOn {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ici 0)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h0 : (u - v) * (f u - f v) = 0) : u = v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hf hu hv hlt))]
  · exact heq
  · linarith [mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (hf hv hu hgt))]

private theorem sum_key_bpr_eq {Arc Hub OD Path : Type*} {T : ℕ}
    [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD] [Fintype Arc] [Fintype Path]
    (M : CoupledModel Arc Hub OD Path T) (z : EuclideanSpace ℝ (FlowKey Path)) (f : Arc → ℝ) :
    (∑ k : FlowKey Path, z k * ∑ a ∈ M.pathArcs k.path, f a) =
      ∑ a : Arc, M.arcFlow z a * f a := by
  have h1 : ∀ k : FlowKey Path,
      z k * ∑ a ∈ M.pathArcs k.path, f a =
        ∑ a : Arc, if a ∈ M.pathArcs k.path then z k * f a else 0 := fun k ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.arcFlow_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

private theorem sum_key_cso_eq {Arc Hub OD Path : Type*} {T : ℕ}
    [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD] [Fintype Path]
    (M : CoupledModel Arc Hub OD Path T) (z : EuclideanSpace ℝ (FlowKey Path)) (g : Hub → ℝ) :
    (∑ k : FlowKey Path,
        z k * (M.keyEnergy k *
          if k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs then
            g (M.pathHub k.path) else 0)) =
      ∑ i ∈ M.csoHubs, M.hubChargingNeed z i * g i := by
  have h1 : ∀ k : FlowKey Path,
      z k * (M.keyEnergy k *
          if k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs then
            g (M.pathHub k.path) else 0) =
        ∑ i ∈ M.csoHubs,
          if k.chargesAtHub = true ∧ M.pathHub k.path = i then
            z k * M.keyEnergy k * g i else 0 := by
    intro k
    by_cases hc : k.chargesAtHub = true
    · by_cases hi : M.pathHub k.path ∈ M.csoHubs
      · have hite : ∀ i ∈ M.csoHubs,
            (if k.chargesAtHub = true ∧ M.pathHub k.path = i then
              z k * M.keyEnergy k * g i else 0) =
              if i = M.pathHub k.path then z k * M.keyEnergy k * g i else 0 := fun i _ ↦ by
          by_cases heq : i = M.pathHub k.path
          · subst heq; simp [hc]
          · simp [hc, heq, Ne.symm heq]
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' M.csoHubs (M.pathHub k.path)]
        simp [hc, hi, mul_assoc]
      · simp only [hc, hi, and_false, ↓reduceIte, mul_zero]
        exact (Finset.sum_eq_zero fun i him ↦ by
          simp [show M.pathHub k.path ≠ i from fun heq ↦ hi (heq ▸ him)]).symm
    · simp [hc]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [M.hubChargingNeed_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

end Helpers

section VariationalInequality

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Smith's variational inequality characterization of Wardrop equilibria: a flow vector `x` is a
Wardrop equilibrium of the coupled routing-charging game at price multiplier `α` if and only if
`x` solves the Stampacchia variational inequality `VI(M.feasibleFlows, M.costVec α)`. -/
theorem isWardropEquilibrium_iff_vi [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) :
    IsWardropEquilibrium M α x ↔
      GameTheory.IsVariationalInequalitySol M.feasibleFlows (M.costVec α) x := by
  classical
  rw [isWardropEquilibrium_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun hx ↦ ⟨fun hwe y hy ↦ ?_, fun hvi k k' hcls hod hxk ↦ ?_⟩
  · have hx' := (M.mem_feasibleFlows x).mp hx
    have hy' := (M.mem_feasibleFlows y).mp hy
    rw [inner_euclidean_eq_sum]
    let keyClass : FlowKey Path → VehicleClass × OD := fun k ↦ (k.vehicleClass, M.pathOD k.path)
    let groups : Finset (VehicleClass × OD) := Finset.univ.image keyClass
    have hsum :
        (∑ k : FlowKey Path, M.costVec α x k * (y - x) k) =
          ∑ p ∈ groups, ∑ k ∈ Finset.univ.filter (fun k ↦ keyClass k = p),
            M.pathCost α x k * (y k - x k) := by
      calc (∑ k : FlowKey Path, M.costVec α x k * (y - x) k)
          = ∑ k : FlowKey Path, M.pathCost α x k * (y k - x k) :=
              Finset.sum_congr rfl fun k _ ↦ by simp [PiLp.sub_apply]
        _ = ∑ p ∈ groups, ∑ k ∈ Finset.univ.filter (fun k ↦ keyClass k = p),
              M.pathCost α x k * (y k - x k) :=
              (Finset.sum_fiberwise_of_maps_to
                (fun k hk ↦ Finset.mem_image_of_mem keyClass hk) _).symm
    rw [hsum]
    refine Finset.sum_nonneg fun p hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨k₀, _, rfl⟩
    set F : Finset (FlowKey Path) := Finset.univ.filter (fun k ↦ keyClass k = keyClass k₀)
    obtain ⟨kmin, hkminF, hkmin⟩ := Finset.exists_min_image F (M.pathCost α x)
      ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, rfl⟩⟩
    set m : ℝ := M.pathCost α x kmin
    have hF_eq : ∀ z : EuclideanSpace ℝ (FlowKey Path),
        ∑ k ∈ F, z k =
          ∑ k : FlowKey Path,
            if k.vehicleClass = k₀.vehicleClass ∧ M.pathOD k.path = M.pathOD k₀.path then
              z k else 0 := fun z ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp [F, keyClass, Prod.ext_iff]) fun _ _ ↦ rfl
    have hshift :
        (∑ k ∈ F, M.pathCost α x k * (y k - x k)) =
          ∑ k ∈ F, (M.pathCost α x k - m) * (y k - x k) := by
      have hdem : ∑ k ∈ F, (y k - x k) = 0 := by
        rw [Finset.sum_sub_distrib, hF_eq y, hF_eq x,
          hy'.2 k₀.vehicleClass (M.pathOD k₀.path),
          hx'.2 k₀.vehicleClass (M.pathOD k₀.path), sub_self]
      have hsub :
          (∑ k ∈ F, M.pathCost α x k * (y k - x k)) - m * ∑ k ∈ F, (y k - x k) =
            ∑ k ∈ F, (M.pathCost α x k - m) * (y k - x k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [show m * ∑ k ∈ F, (y k - x k) = 0 by rw [hdem, mul_zero]]
    rw [hshift]
    refine Finset.sum_nonneg fun k hkF ↦ ?_
    have hk_ge : m ≤ M.pathCost α x k := hkmin k hkF
    have hkx : (M.pathCost α x k - m) * x k = 0 := by
      rcases (hx'.1 k).eq_or_lt with hx0 | hxpos
      · rw [← hx0, mul_zero]
      · have heq_k : keyClass k = keyClass kmin := by
          rw [(Finset.mem_filter.mp hkF).2, (Finset.mem_filter.mp hkminF).2]
        have hcost_eq : M.pathCost α x k = m :=
          le_antisymm (hwe k kmin (congrArg Prod.fst heq_k) (congrArg Prod.snd heq_k) hxpos) hk_ge
        rw [hcost_eq, sub_self, zero_mul]
    linarith [mul_nonneg (sub_nonneg.mpr hk_ge) (hy'.1 k)]
  · have hx' := (M.mem_feasibleFlows x).mp hx
    by_cases hkk : k = k'
    · subst hkk; exact le_rfl
    · let y : EuclideanSpace ℝ (FlowKey Path) :=
        WithLp.toLp 2 fun j ↦ if j = k then 0 else if j = k' then x k' + x k else x j
      have hy : y ∈ M.feasibleFlows := by
        rw [M.mem_feasibleFlows]
        refine ⟨fun j ↦ ?_, fun s ω ↦ ?_⟩
        · change 0 ≤ if j = k then 0 else if j = k' then x k' + x k else x j
          split_ifs
          · exact le_rfl
          · exact add_nonneg (hx'.1 k') (hx'.1 k)
          · exact hx'.1 j
        · have hdiff :
              (∑ j : FlowKey Path,
                  if j.vehicleClass = s ∧ M.pathOD j.path = ω then y j else 0) -
                (∑ j : FlowKey Path,
                  if j.vehicleClass = s ∧ M.pathOD j.path = ω then x j else 0) = 0 := by
            rw [← Finset.sum_sub_distrib]
            have hterm : ∀ j : FlowKey Path,
                (if j.vehicleClass = s ∧ M.pathOD j.path = ω then y j else 0) -
                  (if j.vehicleClass = s ∧ M.pathOD j.path = ω then x j else 0) =
                  (if j = k then
                    if k.vehicleClass = s ∧ M.pathOD k.path = ω then -x k else 0 else 0) +
                  (if j = k' then
                    if k'.vehicleClass = s ∧ M.pathOD k'.path = ω then x k else 0 else 0) := by
              intro j
              by_cases hjk : j = k
              · subst hjk
                change (if j.vehicleClass = s ∧ M.pathOD j.path = ω then
                    (if j = j then 0 else if j = k' then x k' + x j else x j) else 0) - _ = _
                simp only [↓reduceIte, hkk, add_zero]
                split_ifs <;> ring
              · by_cases hjk' : j = k'
                · subst hjk'
                  change (if j.vehicleClass = s ∧ M.pathOD j.path = ω then
                      (if j = k then 0 else if j = j then x j + x k else x j) else 0) - _ = _
                  simp only [hjk, ↓reduceIte, zero_add]
                  split_ifs <;> ring
                · change (if j.vehicleClass = s ∧ M.pathOD j.path = ω then
                      (if j = k then 0 else if j = k' then x k' + x k else x j) else 0) - _ = _
                  simp [hjk, hjk']
            simp_rw [hterm, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcls, hod]
            split_ifs <;> ring
          linarith [hx'.2 s ω]
      have hinner : 0 ≤ inner ℝ (M.costVec α x) (y - x) := hvi y hy
      rw [inner_euclidean_eq_sum] at hinner
      have hterm : ∀ j : FlowKey Path,
          M.costVec α x j * (y - x) j =
            (if j = k then -(M.pathCost α x k * x k) else 0) +
            (if j = k' then M.pathCost α x k' * x k else 0) := by
        intro j
        rw [M.costVec_apply, PiLp.sub_apply]
        by_cases hjk : j = k
        · subst hjk
          change M.pathCost α x j *
            ((if j = j then 0 else if j = k' then x k' + x j else x j) - x j) = _
          simp [hkk]
        · by_cases hjk' : j = k'
          · subst hjk'
            change M.pathCost α x j *
              ((if j = k then 0 else if j = j then x j + x k else x j) - x j) = _
            simp [hjk]
          · change M.pathCost α x j *
              ((if j = k then 0 else if j = k' then x k' + x k else x j) - x j) = _
            simp [hjk, hjk']
      simp_rw [hterm, Finset.sum_add_distrib] at hinner
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hinner
      have hnonneg : 0 ≤ M.pathCost α x k' - M.pathCost α x k :=
        nonneg_of_mul_nonneg_left (by linarith) hxk
      linarith

end VariationalInequality

section BprIntegral

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Closed-form antiderivative of the BPR congestion cost `M.bprDelay a` vanishing at `0`. -/
noncomputable def CoupledModel.bprIntegral (M : CoupledModel Arc Hub OD Path T)
    (a : Arc) (u : ℝ) : ℝ :=
  M.valTime * (M.arcLength a / M.arcSpeed a) * (u + (2 / 5 : ℝ) * u ^ 5 / (M.arcCap a) ^ 4)

/-- Unfolding identity for `CoupledModel.bprIntegral`. -/
theorem CoupledModel.bprIntegral_def (M : CoupledModel Arc Hub OD Path T) (a : Arc) (u : ℝ) :
    M.bprIntegral a u =
      M.valTime * (M.arcLength a / M.arcSpeed a) *
        (u + (2 / 5 : ℝ) * u ^ 5 / (M.arcCap a) ^ 4) := by
  unfold CoupledModel.bprIntegral; rfl

@[simp]
theorem CoupledModel.bprIntegral_zero (M : CoupledModel Arc Hub OD Path T) (a : Arc) :
    M.bprIntegral a 0 = 0 := by
  simp [M.bprIntegral_def]

/-- The BPR antiderivative `M.bprIntegral a` has derivative `M.bprDelay a u` at every `u : ℝ`. -/
theorem CoupledModel.hasDerivAt_bprIntegral (M : CoupledModel Arc Hub OD Path T)
    (a : Arc) (u : ℝ) :
    HasDerivAt (M.bprIntegral a) (M.bprDelay a u) u := by
  have heq : M.bprIntegral a = fun v : ℝ ↦
      M.valTime * (M.arcLength a / M.arcSpeed a) *
        (v + ((2 / 5 : ℝ) / (M.arcCap a) ^ 4) * v ^ 5) :=
    funext fun v ↦ by rw [M.bprIntegral_def]; ring
  rw [heq]
  have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 5) (5 * u ^ 4) u := by
    simpa using hasDerivAt_pow 5 u
  have h2 := ((hasDerivAt_id u).fun_add
    (hpow.const_mul ((2 / 5 : ℝ) / (M.arcCap a) ^ 4))).const_mul
    (M.valTime * (M.arcLength a / M.arcSpeed a))
  have hval :
      M.valTime * (M.arcLength a / M.arcSpeed a) *
          (1 + ((2 / 5 : ℝ) / (M.arcCap a) ^ 4) * (5 * u ^ 4)) =
        M.bprDelay a u := by
    rw [M.bprDelay_def, Optimization.bprLatency_def]
    have hcap : M.arcCap a ≠ 0 := ne_of_gt (M.arcCap_pos a)
    field_simp [hcap]
  rwa [hval] at h2

/-- Fundamental Theorem of Calculus representation: `M.bprIntegral a u` equals the interval
integral `∫ v in 0..u, M.bprDelay a v`. -/
theorem CoupledModel.bprIntegral_eq_intervalIntegral (M : CoupledModel Arc Hub OD Path T)
    (a : Arc) (u : ℝ) :
    M.bprIntegral a u = ∫ v in (0 : ℝ)..u, M.bprDelay a v := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := M.bprIntegral a) (f' := M.bprDelay a) (a := (0 : ℝ)) (b := u)
    (fun v _ ↦ M.hasDerivAt_bprIntegral a v)
    ((M.continuous_bprDelay a).intervalIntegrable 0 u)
  rw [hftc, M.bprIntegral_zero, sub_zero]

/-- Continuity of the BPR antiderivative `M.bprIntegral a`. -/
theorem CoupledModel.continuous_bprIntegral (M : CoupledModel Arc Hub OD Path T) (a : Arc) :
    Continuous (M.bprIntegral a) :=
  continuous_iff_continuousAt.mpr fun u ↦ (M.hasDerivAt_bprIntegral a u).continuousAt

/-- Convexity of the BPR antiderivative `M.bprIntegral a` on `[0, ∞)`. -/
theorem CoupledModel.convexOn_bprIntegral (M : CoupledModel Arc Hub OD Path T) (a : Arc) :
    ConvexOn ℝ (Set.Ici 0) (M.bprIntegral a) := by
  have heq : M.bprIntegral a = fun v : ℝ ↦
      (M.valTime * (M.arcLength a / M.arcSpeed a)) *
        (v + ((2 / 5 : ℝ) / (M.arcCap a) ^ 4) * v ^ 5) :=
    funext fun v ↦ by rw [M.bprIntegral_def]; ring
  rw [heq]
  have hτ : 0 ≤ M.valTime * (M.arcLength a / M.arcSpeed a) :=
    le_of_lt (mul_pos M.valTime_pos (div_pos (M.arcLength_pos a) (M.arcSpeed_pos a)))
  have hc : 0 ≤ (2 / 5 : ℝ) / (M.arcCap a) ^ 4 := by
    have hcap : 0 < M.arcCap a := M.arcCap_pos a
    positivity
  have hpow : ConvexOn ℝ (Set.Ici 0) (fun v : ℝ ↦ ((2 / 5 : ℝ) / (M.arcCap a) ^ 4) * v ^ 5) := by
    simpa [smul_eq_mul] using (convexOn_pow 5).smul hc
  have hsum := (convexOn_id (convex_Ici (0 : ℝ))).add hpow
  simpa [smul_eq_mul] using hsum.smul hτ

end BprIntegral

section BeckmannPotential

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Indicator for whether a decision key pays a fixed (non-CSO-LMP) unit energy price,
corresponding to the set `S` in the paper. -/
def CoupledModel.isFixedPriceKey (M : CoupledModel Arc Hub OD Path T) (k : FlowKey Path) : Bool :=
  !(k.chargesAtHub && decide (M.pathHub k.path ∈ M.csoHubs))

/-- Unfolding identity for `CoupledModel.isFixedPriceKey`. -/
theorem CoupledModel.isFixedPriceKey_def (M : CoupledModel Arc Hub OD Path T) (k : FlowKey Path) :
    M.isFixedPriceKey k = !(k.chargesAtHub && decide (M.pathHub k.path ∈ M.csoHubs)) := by
  unfold CoupledModel.isFixedPriceKey; rfl

/-- Fixed unit energy price component of a decision key (zero for keys charging at CSO hubs,
whose marginal energy price is governed by the LMP function). -/
def CoupledModel.fixedUnitPrice (M : CoupledModel Arc Hub OD Path T) : FlowKey Path → ℝ
  | .gv _ => M.gasPrice
  | .ev1Home _ => M.homePrice
  | .ev0Hub r => if M.pathHub r ∈ M.csoHubs then 0 else M.cityHubPrice
  | .ev1Hub r => if M.pathHub r ∈ M.csoHubs then 0 else M.cityHubPrice

@[simp]
theorem CoupledModel.fixedUnitPrice_gv (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.fixedUnitPrice (.gv r) = M.gasPrice := by rfl

@[simp]
theorem CoupledModel.fixedUnitPrice_ev1Home (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.fixedUnitPrice (.ev1Home r) = M.homePrice := by rfl

@[simp]
theorem CoupledModel.fixedUnitPrice_ev0Hub (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.fixedUnitPrice (.ev0Hub r) = if M.pathHub r ∈ M.csoHubs then 0 else M.cityHubPrice := by rfl

@[simp]
theorem CoupledModel.fixedUnitPrice_ev1Hub (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.fixedUnitPrice (.ev1Hub r) = if M.pathHub r ∈ M.csoHubs then 0 else M.cityHubPrice := by rfl

private theorem CoupledModel.unitEnergyPrice_eq_fixed_add_lmp [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) (k : FlowKey Path) :
    M.unitEnergyPrice α x k =
      M.fixedUnitPrice k +
        if k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs then
          lmpPrice (M.nonflexLoad (M.pathHub k.path)) α (M.hubChargingNeed x (M.pathHub k.path))
        else 0 := by
  cases k with
  | gv r => simp
  | ev1Home r => simp
  | ev0Hub r => by_cases hi : M.pathHub r ∈ M.csoHubs <;> simp [hi]
  | ev1Hub r => by_cases hi : M.pathHub r ∈ M.csoHubs <;> simp [hi]

private theorem CoupledModel.fixedUnitPrice_eq_zero_of_cso
    (M : CoupledModel Arc Hub OD Path T) {k : FlowKey Path}
    (hc : k.chargesAtHub = true) (hi : M.pathHub k.path ∈ M.csoHubs) :
    M.fixedUnitPrice k = 0 := by
  cases k with
  | gv r => simp at hc
  | ev1Home r => simp at hc
  | ev0Hub r => simp only [FlowKey.path_ev0Hub] at hi; simp [hi]
  | ev1Hub r => simp only [FlowKey.path_ev1Hub] at hi; simp [hi]

/-- Repaired Beckmann potential `B(x, α)` for the coupled routing-charging game, summing BPR arc
integrals, public transport fares across all decision keys, fixed energy costs for non-CSO-charging
keys, and the scaled water-filling potential across CSO hubs. -/
noncomputable def CoupledModel.beckmann [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) : ℝ :=
  (∑ a : Arc, M.bprIntegral a (M.arcFlow x a)) +
    (∑ k : FlowKey Path, x k * M.ptFare (M.pathHub k.path)) +
    (∑ k : FlowKey Path, x k * M.keyEnergy k * M.fixedUnitPrice k) +
    α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed x i)

/-- Unfolding identity for `CoupledModel.beckmann`. -/
theorem CoupledModel.beckmann_def [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) :
    M.beckmann α x =
      (∑ a : Arc, M.bprIntegral a (M.arcFlow x a)) +
        (∑ k : FlowKey Path, x k * M.ptFare (M.pathHub k.path)) +
        (∑ k : FlowKey Path, x k * M.keyEnergy k * M.fixedUnitPrice k) +
        α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed x i) := by
  unfold CoupledModel.beckmann; rfl

/-- Exact printed Beckmann potential in the paper, where public transport fares `t_{i_r}` are summed
only over fixed-price keys `S` and omitted for EVs charging at CSO hubs. -/
noncomputable def CoupledModel.beckmannPrinted [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) : ℝ :=
  (∑ a : Arc, M.bprIntegral a (M.arcFlow x a)) +
    (∑ k : FlowKey Path,
      if M.isFixedPriceKey k = true then
        x k * (M.ptFare (M.pathHub k.path) + M.keyEnergy k * M.fixedUnitPrice k)
      else 0) +
    α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed x i)

/-- Unfolding identity for `CoupledModel.beckmannPrinted`. -/
theorem CoupledModel.beckmannPrinted_def [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) :
    M.beckmannPrinted α x =
      (∑ a : Arc, M.bprIntegral a (M.arcFlow x a)) +
        (∑ k : FlowKey Path,
          if M.isFixedPriceKey k = true then
            x k * (M.ptFare (M.pathHub k.path) + M.keyEnergy k * M.fixedUnitPrice k)
          else 0) +
        α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed x i) := by
  unfold CoupledModel.beckmannPrinted; rfl

/-- Exact difference between the repaired Beckmann potential and the printed formula: the missing
public transport fare contribution of EVs charging at CSO hubs. -/
theorem CoupledModel.beckmann_sub_beckmannPrinted [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) :
    M.beckmann α x - M.beckmannPrinted α x =
      ∑ k : FlowKey Path,
        if k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs then
          x k * M.ptFare (M.pathHub k.path)
        else 0 := by
  rw [M.beckmann_def, M.beckmannPrinted_def]
  have hlin :
      (∑ k : FlowKey Path, x k * M.ptFare (M.pathHub k.path)) +
        (∑ k : FlowKey Path, x k * M.keyEnergy k * M.fixedUnitPrice k) -
        (∑ k : FlowKey Path,
          if M.isFixedPriceKey k = true then
            x k * (M.ptFare (M.pathHub k.path) + M.keyEnergy k * M.fixedUnitPrice k)
          else 0) =
      ∑ k : FlowKey Path,
        if k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs then
          x k * M.ptFare (M.pathHub k.path)
        else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs
    · have hf : M.isFixedPriceKey k = false := by rw [M.isFixedPriceKey_def]; simp [hk.1, hk.2]
      simp [hk, hf, M.fixedUnitPrice_eq_zero_of_cso hk.1 hk.2]
    · have ht : M.isFixedPriceKey k = true := by
        rw [M.isFixedPriceKey_def]
        by_cases hc : k.chargesAtHub = true
        · simp [hc, show M.pathHub k.path ∉ M.csoHubs from fun hi ↦ hk ⟨hc, hi⟩]
        · simp [Bool.eq_false_iff.mpr hc]
      simp [hk, ht]
      ring
  linarith

/-- The printed Beckmann potential coincides with the repaired potential whenever public transport
fares vanish at all CSO hubs. -/
theorem CoupledModel.beckmannPrinted_eq_beckmann_of_ptFare_zero [Fintype Arc] [Fintype Path]
    [NeZero T] (M : CoupledModel Arc Hub OD Path T)
    (hfare : ∀ i ∈ M.csoHubs, M.ptFare i = 0) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) :
    M.beckmannPrinted α x = M.beckmann α x := by
  have hdiff := M.beckmann_sub_beckmannPrinted α x
  have hzero :
      (∑ k : FlowKey Path,
        if k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs then
          x k * M.ptFare (M.pathHub k.path)
        else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with hk
      · rw [hfare (M.pathHub k.path) hk.2, mul_zero]
      · rfl
  linarith

/-- Joint continuity of the Beckmann potential `(α, x) ↦ M.beckmann α x` on
`ℝ × M.feasibleFlows`. -/
theorem CoupledModel.continuousOn_beckmann [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (FlowKey Path) ↦ M.beckmann p.1 p.2)
      (Set.univ ×ˢ M.feasibleFlows) := by
  simp_rw [M.beckmann_def]
  have h1 : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (FlowKey Path) ↦
        ∑ a : Arc, M.bprIntegral a (M.arcFlow p.2 a))
      (Set.univ ×ˢ M.feasibleFlows) :=
    continuousOn_finset_sum_real Finset.univ fun a _ ↦
      ((M.continuous_bprIntegral a).comp
        ((M.continuous_arcFlow a).comp continuous_snd)).continuousOn
  have h2 : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (FlowKey Path) ↦
        ∑ k : FlowKey Path, p.2 k * M.ptFare (M.pathHub k.path))
      (Set.univ ×ˢ M.feasibleFlows) :=
    continuousOn_finset_sum_real Finset.univ fun k _ ↦
      (((PiLp.continuous_apply 2 (fun _ : FlowKey Path ↦ ℝ) k).comp
        continuous_snd).mul continuous_const).continuousOn
  have h3 : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (FlowKey Path) ↦
        ∑ k : FlowKey Path, p.2 k * M.keyEnergy k * M.fixedUnitPrice k)
      (Set.univ ×ˢ M.feasibleFlows) :=
    continuousOn_finset_sum_real Finset.univ fun k _ ↦
      ((((PiLp.continuous_apply 2 (fun _ : FlowKey Path ↦ ℝ) k).comp
        continuous_snd).mul continuous_const).mul continuous_const).continuousOn
  have h4 : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (FlowKey Path) ↦
        p.1 * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed p.2 i))
      (Set.univ ×ˢ M.feasibleFlows) := by
    refine continuousOn_fst.mul (continuousOn_finset_sum_real M.csoHubs fun i _ ↦ ?_)
    exact (wfValue_continuousOn (M.nonflexLoad_mono i)).comp
      ((M.continuous_hubChargingNeed i).comp continuous_snd).continuousOn
      fun p hp ↦ M.hubChargingNeed_nonneg ((M.mem_feasibleFlows p.2).mp hp.2).1 i
  exact ((h1.add h2).add h3).add h4

/-- Continuity of the Beckmann potential `x ↦ M.beckmann α x` on `M.feasibleFlows` for any fixed
price multiplier `α`. -/
theorem CoupledModel.continuousOn_beckmann_flow [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) :
    ContinuousOn (M.beckmann α) M.feasibleFlows := by
  have h : M.beckmann α =
      (fun p : ℝ × EuclideanSpace ℝ (FlowKey Path) ↦ M.beckmann p.1 p.2) ∘
        fun x ↦ (α, x) := rfl
  rw [h]
  exact M.continuousOn_beckmann.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hx ↦ ⟨trivial, hx⟩

/-- Convexity of the Beckmann potential `x ↦ M.beckmann α x` on `M.feasibleFlows` for every
nonnegative price multiplier `α ≥ 0`. -/
theorem CoupledModel.convexOn_beckmann [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ M.feasibleFlows (M.beckmann α) := by
  have heq : M.beckmann α = fun x ↦
      (∑ a : Arc, M.bprIntegral a (M.arcFlow x a)) +
        (∑ k : FlowKey Path, x k * M.ptFare (M.pathHub k.path)) +
        (∑ k : FlowKey Path, x k * M.keyEnergy k * M.fixedUnitPrice k) +
        α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed x i) :=
    funext fun x ↦ M.beckmann_def α x
  rw [heq]
  have hconv := M.feasibleFlows_convex
  have h1 : ConvexOn ℝ M.feasibleFlows (fun x ↦ ∑ a : Arc, M.bprIntegral a (M.arcFlow x a)) := by
    refine convexOn_finset_sum_real Finset.univ hconv fun a _ ↦ ⟨hconv, ?_⟩
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    dsimp only
    rw [M.arcFlow_add, M.arcFlow_smul, M.arcFlow_smul]
    exact (M.convexOn_bprIntegral a).2
      (M.arcFlow_nonneg ((M.mem_feasibleFlows x).mp hx).1 a)
      (M.arcFlow_nonneg ((M.mem_feasibleFlows y).mp hy).1 a) hc₁ hc₂ hsum
  have h2 : ConvexOn ℝ M.feasibleFlows
      (fun x ↦ ∑ k : FlowKey Path, x k * M.ptFare (M.pathHub k.path)) :=
    convexOn_finset_sum_real Finset.univ hconv fun k _ ↦ ⟨hconv, fun x _ y _ c₁ c₂ _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have h3 : ConvexOn ℝ M.feasibleFlows
      (fun x ↦ ∑ k : FlowKey Path, x k * M.keyEnergy k * M.fixedUnitPrice k) :=
    convexOn_finset_sum_real Finset.univ hconv fun k _ ↦ ⟨hconv, fun x _ y _ c₁ c₂ _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have h4 : ConvexOn ℝ M.feasibleFlows
      (fun x ↦ α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed x i)) := by
    have hwf : ConvexOn ℝ M.feasibleFlows
        (fun x ↦ ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed x i)) := by
      refine convexOn_finset_sum_real M.csoHubs hconv fun i _ ↦ ⟨hconv, ?_⟩
      intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
      dsimp only
      rw [M.hubChargingNeed_add, M.hubChargingNeed_smul, M.hubChargingNeed_smul]
      exact (convexOn_wfValue (M.nonflexLoad_mono i)).2
        (M.hubChargingNeed_nonneg ((M.mem_feasibleFlows x).mp hx).1 i)
        (M.hubChargingNeed_nonneg ((M.mem_feasibleFlows y).mp hy).1 i) hc₁ hc₂ hsum
    simpa [smul_eq_mul] using hwf.smul hα
  exact ((h1.add h2).add h3).add h4

/-- Directional derivative of the Beckmann potential along the feasible line segment from `x` to
`y`: at `t = 0` within `[0, 1]`, its derivative equals `inner ℝ (M.costVec α x) (y - x)`. -/
theorem CoupledModel.hasDerivWithinAt_beckmann_segment [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    {x y : EuclideanSpace ℝ (FlowKey Path)}
    (hx : x ∈ M.feasibleFlows) (hy : y ∈ M.feasibleFlows) :
    HasDerivWithinAt (fun t : ℝ ↦ M.beckmann α ((1 - t) • x + t • y))
      (inner ℝ (M.costVec α x) (y - x)) (Set.Icc 0 1) 0 := by
  let γ : ℝ → EuclideanSpace ℝ (FlowKey Path) := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M.feasibleFlows := fun t ht ↦
    M.feasibleFlows_convex hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_apply : ∀ (k : FlowKey Path) (t : ℝ), γ t k = x k + t * (y k - x k) := fun k t ↦ by
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hγ_arc : ∀ (a : Arc) (t : ℝ),
      M.arcFlow (γ t) a = M.arcFlow x a + t * (M.arcFlow y a - M.arcFlow x a) := fun a t ↦ by
    simp only [γ, M.arcFlow_add, M.arcFlow_smul]; ring
  have hγ_hub : ∀ (i : Hub) (t : ℝ),
      M.hubChargingNeed (γ t) i =
        M.hubChargingNeed x i + t * (M.hubChargingNeed y i - M.hubChargingNeed x i) :=
    fun i t ↦ by simp only [γ, M.hubChargingNeed_add, M.hubChargingNeed_smul]; ring
  have h1 : HasDerivWithinAt
      (fun t : ℝ ↦ ∑ a : Arc, M.bprIntegral a (M.arcFlow (γ t) a))
      (∑ a : Arc, M.bprDelay a (M.arcFlow x a) * (M.arcFlow y a - M.arcFlow x a))
      (Set.Icc 0 1) 0 := by
    refine hasDerivWithinAt_finset_sum_real Finset.univ fun a _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ M.arcFlow (γ t) a) (M.arcFlow y a - M.arcFlow x a) 0 := by
      rw [show (fun t ↦ M.arcFlow (γ t) a) = _ from funext (hγ_arc a)]
      exact hasDerivAt_affine_zero _ _
    have hcomp := (M.hasDerivAt_bprIntegral a (M.arcFlow (γ 0) a)).comp 0 hlin
    rw [show M.arcFlow (γ 0) a = M.arcFlow x a by simp [hγ_arc a]] at hcomp
    exact hcomp.hasDerivWithinAt
  have h2 : HasDerivWithinAt
      (fun t : ℝ ↦ ∑ k : FlowKey Path, γ t k * M.ptFare (M.pathHub k.path))
      (∑ k : FlowKey Path, (y k - x k) * M.ptFare (M.pathHub k.path))
      (Set.Icc 0 1) 0 := by
    refine hasDerivWithinAt_finset_sum_real Finset.univ fun k _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ γ t k) (y k - x k) 0 := by
      rw [show (fun t ↦ γ t k) = _ from funext (hγ_apply k)]
      exact hasDerivAt_affine_zero _ _
    exact (hlin.mul_const (M.ptFare (M.pathHub k.path))).hasDerivWithinAt
  have h3 : HasDerivWithinAt
      (fun t : ℝ ↦ ∑ k : FlowKey Path, γ t k * M.keyEnergy k * M.fixedUnitPrice k)
      (∑ k : FlowKey Path, (y k - x k) * M.keyEnergy k * M.fixedUnitPrice k)
      (Set.Icc 0 1) 0 := by
    refine hasDerivWithinAt_finset_sum_real Finset.univ fun k _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ γ t k) (y k - x k) 0 := by
      rw [show (fun t ↦ γ t k) = _ from funext (hγ_apply k)]
      exact hasDerivAt_affine_zero _ _
    exact ((hlin.mul_const (M.keyEnergy k)).mul_const (M.fixedUnitPrice k)).hasDerivWithinAt
  have h4 : HasDerivWithinAt
      (fun t : ℝ ↦ α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed (γ t) i))
      (∑ i ∈ M.csoHubs,
        lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) *
          (M.hubChargingNeed y i - M.hubChargingNeed x i))
      (Set.Icc 0 1) 0 := by
    rw [show (fun t : ℝ ↦
        α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed (γ t) i)) =
        fun t ↦ ∑ i ∈ M.csoHubs, α * wfValue (M.nonflexLoad i) (M.hubChargingNeed (γ t) i) from
      funext fun t ↦ Finset.mul_sum ..]
    refine hasDerivWithinAt_finset_sum_real M.csoHubs fun i _ ↦ ?_
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ M.hubChargingNeed (γ t) i)
        (M.hubChargingNeed y i - M.hubChargingNeed x i) (Set.Icc 0 1) 0 := by
      rw [show (fun t ↦ M.hubChargingNeed (γ t) i) = _ from funext (hγ_hub i)]
      exact (hasDerivAt_affine_zero _ _).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun t : ℝ ↦ M.hubChargingNeed (γ t) i) (Set.Icc 0 1) (Set.Ici 0) :=
      fun t ht ↦ M.hubChargingNeed_nonneg ((M.mem_feasibleFlows (γ t)).mp (hγ_mem t ht)).1 i
    have hwf := hasDerivWithinAt_mul_wfValue (M.nonflexLoad_mono i) α
      (M.hubChargingNeed_nonneg ((M.mem_feasibleFlows x).mp hx).1 i)
    have hγ0 : M.hubChargingNeed (γ 0) i = M.hubChargingNeed x i := by simp [hγ_hub i]
    rw [← hγ0] at hwf
    have hcomp := hwf.comp (0 : ℝ) hlin hmaps
    rw [hγ0] at hcomp
    exact hcomp
  have htot := ((h1.fun_add h2).fun_add h3).fun_add h4
  have hfun_eq : (fun t : ℝ ↦ M.beckmann α ((1 - t) • x + t • y)) =
      fun t ↦
        (∑ a : Arc, M.bprIntegral a (M.arcFlow (γ t) a)) +
          (∑ k : FlowKey Path, γ t k * M.ptFare (M.pathHub k.path)) +
          (∑ k : FlowKey Path, γ t k * M.keyEnergy k * M.fixedUnitPrice k) +
          α * ∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed (γ t) i) :=
    funext fun t ↦ M.beckmann_def α (γ t)
  have hderiv_eq :
      (∑ a : Arc, M.bprDelay a (M.arcFlow x a) * (M.arcFlow y a - M.arcFlow x a)) +
        (∑ k : FlowKey Path, (y k - x k) * M.ptFare (M.pathHub k.path)) +
        (∑ k : FlowKey Path, (y k - x k) * M.keyEnergy k * M.fixedUnitPrice k) +
        (∑ i ∈ M.csoHubs,
          lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) *
            (M.hubChargingNeed y i - M.hubChargingNeed x i)) =
      inner ℝ (M.costVec α x) (y - x) := by
    rw [inner_euclidean_eq_sum]
    have hbpr :
        (∑ a : Arc, M.bprDelay a (M.arcFlow x a) * (M.arcFlow y a - M.arcFlow x a)) =
          ∑ k : FlowKey Path,
            (y - x) k * ∑ a ∈ M.pathArcs k.path, M.bprDelay a (M.arcFlow x a) := by
      rw [sum_key_bpr_eq M (y - x) (fun a ↦ M.bprDelay a (M.arcFlow x a))]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [M.arcFlow_sub]; ring
    have hcso :
        (∑ i ∈ M.csoHubs,
          lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) *
            (M.hubChargingNeed y i - M.hubChargingNeed x i)) =
          ∑ k : FlowKey Path,
            (y - x) k * (M.keyEnergy k *
              if k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs then
                lmpPrice (M.nonflexLoad (M.pathHub k.path)) α
                  (M.hubChargingNeed x (M.pathHub k.path))
              else 0) := by
      rw [sum_key_cso_eq M (y - x)
        (fun i ↦ lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i))]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [M.hubChargingNeed_sub]; ring
    rw [hbpr, hcso, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [M.costVec_apply, M.pathCost_def, M.unitEnergyPrice_eq_fixed_add_lmp, PiLp.sub_apply]
    ring
  rw [hfun_eq, ← hderiv_eq]
  exact htot

end BeckmannPotential

section Proposition1

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

private theorem hasDerivWithinAt_tendsto_slope_Ioo {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivWithinAt g d (Set.Icc 0 1) 0) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds d) := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hg.mono Set.Ioo_subset_Icc_self)
  have heq : Set.Ioo (0 : ℝ) 1 \ {0} = Set.Ioo 0 1 := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, and_iff_left_iff_imp]
    intro ht h0; linarith [ht.1]
  rw [heq] at hslope
  have hfun : slope g 0 = fun t : ℝ ↦ t⁻¹ * (g t - g 0) :=
    funext fun t ↦ by rw [slope_def_field, sub_zero, div_eq_inv_mul]
  rwa [hfun] at hslope

private theorem nhdsWithin_Ioo_zero_one_neBot :
    (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
  rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo (zero_ne_one' ℝ)]
  exact Set.left_mem_Icc.mpr zero_le_one

/-- Proposition 1 (necessity / KKT direction): for any price multiplier `α : ℝ`, every local
minimum of the Beckmann potential `M.beckmann α` on `M.feasibleFlows` is a Wardrop equilibrium. -/
theorem CoupledModel.isWardropEquilibrium_of_isLocalMinOn_beckmann [Fintype Arc] [Fintype Path]
    [NeZero T] (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    {x : EuclideanSpace ℝ (FlowKey Path)} (hx : x ∈ M.feasibleFlows)
    (hmin : IsLocalMinOn (M.beckmann α) M.feasibleFlows x) :
    IsWardropEquilibrium M α x := by
  rw [isWardropEquilibrium_iff_vi, GameTheory.isVariationalInequalitySol_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (FlowKey Path) := fun t ↦ (1 - t) • x + t • y
  let g : ℝ → ℝ := fun t ↦ M.beckmann α (γ t)
  have hslope := hasDerivWithinAt_tendsto_slope_Ioo
    (M.hasDerivWithinAt_beckmann_segment α hx hy)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have htend_γ : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioo 0 1)) (nhdsWithin x M.feasibleFlows) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
      (hγ0 ▸ hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        M.feasibleFlows_convex hx hy (by linarith [ht.2]) ht.1.le (sub_add_cancel 1 t))
  have hev_min : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo 0 1), g 0 ≤ g t := by
    have h : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo 0 1), M.beckmann α x ≤ M.beckmann α (γ t) :=
      Filter.eventually_map.mp (hmin.filter_mono htend_γ)
    simpa [g, hγ0] using h
  have hev_nonneg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo 0 1), 0 ≤ t⁻¹ * (g t - g 0) := by
    filter_upwards [hev_min, self_mem_nhdsWithin] with t ht_min ht_mem
    exact mul_nonneg (inv_nonneg.mpr ht_mem.1.le) (sub_nonneg.mpr ht_min)
  have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := nhdsWithin_Ioo_zero_one_neBot
  exact ge_of_tendsto hslope hev_nonneg

/-- Proposition 1 (global equivalence for `α ≥ 0`): a feasible flow `x` is a global minimizer of
the Beckmann potential `M.beckmann α` on `M.feasibleFlows` if and only if `x` is a Wardrop
equilibrium. -/
theorem CoupledModel.isMinOn_beckmann_iff_isWardropEquilibrium [Fintype Arc] [Fintype Path]
    [NeZero T] (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (FlowKey Path)} (hx : x ∈ M.feasibleFlows) :
    IsMinOn (M.beckmann α) M.feasibleFlows x ↔ IsWardropEquilibrium M α x := by
  refine ⟨fun hmin ↦ M.isWardropEquilibrium_of_isLocalMinOn_beckmann α hx hmin.isLocalMinOn,
    fun hwe y hy ↦ ?_⟩
  have hinner : 0 ≤ inner ℝ (M.costVec α x) (y - x) :=
    ((isWardropEquilibrium_iff_vi M α x).mp hwe).inner_nonneg hy
  let g : ℝ → ℝ := fun t ↦ M.beckmann α ((1 - t) • x + t • y)
  have hslope := hasDerivWithinAt_tendsto_slope_Ioo
    (M.hasDerivWithinAt_beckmann_segment α hx hy)
  have hg0 : g 0 = M.beckmann α x := by simp [g]
  have hev_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo 0 1),
      t⁻¹ * (g t - g 0) ≤ M.beckmann α y - M.beckmann α x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hconv := (M.convexOn_beckmann hα).2 hx hy (by linarith [ht.2]) ht.1.le (sub_add_cancel 1 t)
    have hsub : g t - g 0 ≤ t * (M.beckmann α y - M.beckmann α x) := by
      simp only [g, smul_eq_mul] at hconv ⊢; linarith [hg0]
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht.1), one_mul] at hmul
  have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := nhdsWithin_Ioo_zero_one_neBot
  have hle : inner ℝ (M.costVec α x) (y - x) ≤ M.beckmann α y - M.beckmann α x :=
    le_of_tendsto hslope hev_le
  change M.beckmann α x ≤ M.beckmann α y
  linarith

/-- Proposition 1 (local equivalence for `α ≥ 0`): a feasible flow `x` is a local minimizer of
the Beckmann potential `M.beckmann α` on `M.feasibleFlows` if and only if `x` is a Wardrop
equilibrium. -/
theorem CoupledModel.isLocalMinOn_beckmann_iff_isWardropEquilibrium [Fintype Arc] [Fintype Path]
    [NeZero T] (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (FlowKey Path)} (hx : x ∈ M.feasibleFlows) :
    IsLocalMinOn (M.beckmann α) M.feasibleFlows x ↔ IsWardropEquilibrium M α x :=
  ⟨M.isWardropEquilibrium_of_isLocalMinOn_beckmann α hx,
    fun hwe ↦ ((M.isMinOn_beckmann_iff_isWardropEquilibrium hα hx).mpr hwe).isLocalMinOn⟩

/-- Existence of a Wardrop equilibrium for every nonnegative price multiplier `α ≥ 0`, obtained
by minimizing the continuous Beckmann potential over the nonempty compact feasible flow polytope. -/
theorem CoupledModel.exists_wardropEquilibrium [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α) :
    ∃ x, IsWardropEquilibrium M α x := by
  have : Fintype Arc := Fintype.ofFinite Arc
  obtain ⟨x, hx, hmin⟩ := M.feasibleFlows_isCompact.exists_isMinOn
    M.feasibleFlows_nonempty (M.continuousOn_beckmann_flow α)
  exact ⟨x, (M.isMinOn_beckmann_iff_isWardropEquilibrium hα hx).mp hmin⟩

end Proposition1

section Proposition2

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Exact monotonicity identity for the coupled cost operator: the inner product
`inner ℝ (M.costVec α x - M.costVec α y) (x - y)` decomposes into the sum of arc congestion
differences and CSO hub LMP differences. -/
theorem CoupledModel.inner_costVec_sub_eq [Fintype Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x y : EuclideanSpace ℝ (FlowKey Path)) :
    inner ℝ (M.costVec α x - M.costVec α y) (x - y) =
      (∑ a : Arc, (M.arcFlow x a - M.arcFlow y a) *
          (M.bprDelay a (M.arcFlow x a) - M.bprDelay a (M.arcFlow y a))) +
        ∑ i ∈ M.csoHubs, (M.hubChargingNeed x i - M.hubChargingNeed y i) *
          (lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) -
            lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed y i)) := by
  rw [inner_euclidean_eq_sum]
  have hbpr :
      (∑ a : Arc, (M.arcFlow x a - M.arcFlow y a) *
          (M.bprDelay a (M.arcFlow x a) - M.bprDelay a (M.arcFlow y a))) =
        ∑ k : FlowKey Path, (x - y) k *
          ∑ a ∈ M.pathArcs k.path,
            (M.bprDelay a (M.arcFlow x a) - M.bprDelay a (M.arcFlow y a)) := by
    rw [sum_key_bpr_eq M (x - y)
      (fun a ↦ M.bprDelay a (M.arcFlow x a) - M.bprDelay a (M.arcFlow y a))]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [M.arcFlow_sub]
  have hcso :
      (∑ i ∈ M.csoHubs, (M.hubChargingNeed x i - M.hubChargingNeed y i) *
          (lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) -
            lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed y i))) =
        ∑ k : FlowKey Path, (x - y) k *
          (M.keyEnergy k *
            if k.chargesAtHub = true ∧ M.pathHub k.path ∈ M.csoHubs then
              lmpPrice (M.nonflexLoad (M.pathHub k.path)) α
                (M.hubChargingNeed x (M.pathHub k.path)) -
              lmpPrice (M.nonflexLoad (M.pathHub k.path)) α
                (M.hubChargingNeed y (M.pathHub k.path))
            else 0) := by
    rw [sum_key_cso_eq M (x - y)
      (fun i ↦ lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) -
        lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed y i))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [M.hubChargingNeed_sub]
  rw [hbpr, hcso, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, M.costVec_apply, M.costVec_apply, M.pathCost_def, M.pathCost_def,
    M.unitEnergyPrice_eq_fixed_add_lmp, M.unitEnergyPrice_eq_fixed_add_lmp,
    Finset.sum_sub_distrib]
  split_ifs <;> ring

private theorem CoupledModel.we_monotone_terms_zero [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α)
    {x y : EuclideanSpace ℝ (FlowKey Path)}
    (hx : IsWardropEquilibrium M α x) (hy : IsWardropEquilibrium M α y) :
    (∀ a : Arc, (M.arcFlow x a - M.arcFlow y a) *
        (M.bprDelay a (M.arcFlow x a) - M.bprDelay a (M.arcFlow y a)) = 0) ∧
      (∀ i ∈ M.csoHubs, (M.hubChargingNeed x i - M.hubChargingNeed y i) *
        (lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) -
          lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed y i)) = 0) := by
  have : Fintype Arc := Fintype.ofFinite Arc
  have hvix := (isWardropEquilibrium_iff_vi M α x).mp hx
  have hviy := (isWardropEquilibrium_iff_vi M α y).mp hy
  have hxnn := ((M.mem_feasibleFlows x).mp hvix.mem).1
  have hynn := ((M.mem_feasibleFlows y).mp hviy.mem).1
  have h1 : 0 ≤ inner ℝ (M.costVec α x) (y - x) := hvix.inner_nonneg hviy.mem
  have h2 : 0 ≤ inner ℝ (M.costVec α y) (x - y) := hviy.inner_nonneg hvix.mem
  have hle : inner ℝ (M.costVec α x - M.costVec α y) (x - y) ≤ 0 := by
    rw [show y - x = -(x - y) by abel, inner_neg_right] at h1
    rw [inner_sub_left]; linarith
  rw [M.inner_costVec_sub_eq α x y] at hle
  have harc_nn : ∀ a : Arc,
      0 ≤ (M.arcFlow x a - M.arcFlow y a) *
        (M.bprDelay a (M.arcFlow x a) - M.bprDelay a (M.arcFlow y a)) := fun a ↦
    mul_sub_nonneg_of_monotoneOn (M.monotoneOn_bprDelay a)
      (M.arcFlow_nonneg hxnn a) (M.arcFlow_nonneg hynn a)
  have hhub_nn : ∀ i ∈ M.csoHubs,
      0 ≤ (M.hubChargingNeed x i - M.hubChargingNeed y i) *
        (lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) -
          lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed y i)) := fun i _ ↦
    mul_sub_nonneg_of_monotoneOn (lmpPrice_monotoneOn (M.nonflexLoad_mono i) hα)
      (M.hubChargingNeed_nonneg hxnn i) (M.hubChargingNeed_nonneg hynn i)
  have harc_sum_nn : 0 ≤ ∑ a : Arc, (M.arcFlow x a - M.arcFlow y a) *
      (M.bprDelay a (M.arcFlow x a) - M.bprDelay a (M.arcFlow y a)) :=
    Finset.sum_nonneg fun a _ ↦ harc_nn a
  have hhub_sum_nn : 0 ≤ ∑ i ∈ M.csoHubs, (M.hubChargingNeed x i - M.hubChargingNeed y i) *
      (lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) -
        lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed y i)) :=
    Finset.sum_nonneg hhub_nn
  have hsum_arc_zero : (∑ a : Arc,
      (M.arcFlow x a - M.arcFlow y a) *
        (M.bprDelay a (M.arcFlow x a) - M.bprDelay a (M.arcFlow y a))) = 0 := by
    linarith
  have hsum_hub_zero : (∑ i ∈ M.csoHubs,
      (M.hubChargingNeed x i - M.hubChargingNeed y i) *
        (lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) -
          lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed y i))) = 0 := by
    linarith
  exact ⟨fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ harc_nn b).mp
      hsum_arc_zero a (Finset.mem_univ a),
    fun i hi ↦ (Finset.sum_eq_zero_iff_of_nonneg hhub_nn).mp hsum_hub_zero i hi⟩

/-- Proposition 2 (arc-flow uniqueness for `α ≥ 0`): any two Wardrop equilibria induce the exact
same total vehicle flow on every road arc. -/
theorem CoupledModel.wardropEquilibrium_arcFlow_unique [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α)
    {x y : EuclideanSpace ℝ (FlowKey Path)}
    (hx : IsWardropEquilibrium M α x) (hy : IsWardropEquilibrium M α y) :
    ∀ a : Arc, M.arcFlow x a = M.arcFlow y a := fun a ↦
  eq_of_mul_sub_eq_zero_of_strictMonoOn (M.strictMonoOn_bprDelay a)
    (M.arcFlow_nonneg ((M.mem_feasibleFlows x).mp ((isWardropEquilibrium_iff M α x).mp hx).1).1 a)
    (M.arcFlow_nonneg ((M.mem_feasibleFlows y).mp ((isWardropEquilibrium_iff M α y).mp hy).1).1 a)
    ((M.we_monotone_terms_zero hα hx hy).1 a)

/-- Proposition 2 (arc-congestion uniqueness for `α ≥ 0`): any two Wardrop equilibria induce the
exact same BPR congestion cost on every road arc. -/
theorem CoupledModel.wardropEquilibrium_bprDelay_unique [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α)
    {x y : EuclideanSpace ℝ (FlowKey Path)}
    (hx : IsWardropEquilibrium M α x) (hy : IsWardropEquilibrium M α y) :
    ∀ a : Arc, M.bprDelay a (M.arcFlow x a) = M.bprDelay a (M.arcFlow y a) :=
  fun a ↦ congrArg (M.bprDelay a) (M.wardropEquilibrium_arcFlow_unique hα hx hy a)

/-- Proposition 2 (arc-flow and CSO-hub charging-need uniqueness for `α > 0`): for any strictly
positive price multiplier `α > 0`, any two Wardrop equilibria share both the same arc flows and the
same total charging need at every CSO hub. -/
theorem CoupledModel.wardropEquilibrium_hubChargingNeed_unique [Finite Arc] [Fintype Path]
    [NeZero T] (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ (FlowKey Path)}
    (hx : IsWardropEquilibrium M α x) (hy : IsWardropEquilibrium M α y) :
    (∀ a : Arc, M.arcFlow x a = M.arcFlow y a) ∧
      (∀ i ∈ M.csoHubs, M.hubChargingNeed x i = M.hubChargingNeed y i) :=
  ⟨M.wardropEquilibrium_arcFlow_unique hα.le hx hy, fun i hi ↦
    eq_of_mul_sub_eq_zero_of_strictMonoOn (lmpPrice_strictMonoOn (M.nonflexLoad_mono i) hα)
      (M.hubChargingNeed_nonneg
        ((M.mem_feasibleFlows x).mp ((isWardropEquilibrium_iff M α x).mp hx).1).1 i)
      (M.hubChargingNeed_nonneg
        ((M.mem_feasibleFlows y).mp ((isWardropEquilibrium_iff M α y).mp hy).1).1 i)
      ((M.we_monotone_terms_zero hα.le hx hy).2 i hi)⟩

/-- Proposition 2 (LMP uniqueness for `α ≥ 0`): any two Wardrop equilibria induce the exact same
Locational Marginal Price at every CSO hub (including at `α = 0`, where all LMPs vanish). -/
theorem CoupledModel.wardropEquilibrium_lmpPrice_unique [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α)
    {x y : EuclideanSpace ℝ (FlowKey Path)}
    (hx : IsWardropEquilibrium M α x) (hy : IsWardropEquilibrium M α y) :
    ∀ i ∈ M.csoHubs,
      lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed x i) =
        lmpPrice (M.nonflexLoad i) α (M.hubChargingNeed y i) := by
  rcases hα.eq_or_lt with rfl | hpos
  · intro i _; simp
  · intro i hi
    exact congrArg (lmpPrice (M.nonflexLoad i) α)
      ((M.wardropEquilibrium_hubChargingNeed_unique hpos hx hy).2 i hi)

end Proposition2

end Papers.arxiv_2012_06392

end
