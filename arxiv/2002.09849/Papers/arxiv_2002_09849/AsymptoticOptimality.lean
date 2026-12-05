module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Zhang, Yong Zeng, Rui Zhang,
   "Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization",
   arXiv:2002.09849 (v1), https://arxiv.org/abs/2002.09849. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09849.TimeSharingDuality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Antenna UAV Data Harvesting: Endpoint Augmentation and Asymptotic Optimality of (P1)

Formalization of Footnote 1 and the large-horizon / high-speed asymptotic optimality claim at the
end of Section III-C (`paper.tex:564`) of *Multi-Antenna UAV Data Harvesting: Joint Trajectory and
Communication Optimization* by Jingwei Zhang, Yong Zeng, and Rui Zhang (`arXiv:2002.09849v1`).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `endpoint_augmented_timeSharing_same_value`: adding `q_I, q_F` with zero hovering duration
  preserves feasibility, optimality, and max-min rate.
- `tourWaypoints`, `tourDist`, `asymptotic_optimality_P1_of_large_T_or_speed`,
  `asymptotic_optimality_P1_tendsto_T`, `asymptotic_optimality_P1_large_speed`: constructive
  hover-and-fly trajectory for `(P1)` with at most `⌈D_tour / (v_h δ)⌉ + Ω + 1` transit slots
  and explicit convergence to the `(P2)` time-sharing rate as `T → ∞` or `v_h → ∞`.
-/

public section

namespace Papers.arxiv_2002_09849

open scoped BigOperators

private theorem stationarySlotRate_nonneg_aux {K : ℕ} {M : ℕ} {γ₀ : ℝ} (hγ : 0 ≤ γ₀)
    (α z : ℝ) (d : Fin K → PlanePos) (q : PlanePos) {a p : Fin K → ℝ}
    (hmode : IsValidHoverMode M a p) (k : Fin K) :
    0 ≤ stationarySlotRate M γ₀ α z d q a p k := by
  rw [isValidHoverMode_def] at hmode
  rcases hmode with ⟨haM, habin, hp⟩
  have hKn_le : (numActiveUsers a : ℝ) ≤ (M : ℝ) := by
    rw [← sum_eq_numActiveUsers_of_binary habin]; exact haM
  have hmux_nonneg : 0 ≤ muxGain M (numActiveUsers a) := by
    rw [muxGain_def]
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg M
    · linarith
  have ha_nonneg : 0 ≤ a k := by rcases habin k with h0 | h1 <;> linarith
  have hsnr_nonneg : 0 ≤ muxGain M (numActiveUsers a) * p k * γ₀ /
      (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hmux_nonneg (hp k)) hγ) (Real.rpow_nonneg (by positivity) _)
  rw [stationarySlotRate_apply]
  exact mul_nonneg ha_nonneg (Real.logb_nonneg one_lt_two (by linarith))

private theorem sum_fin_eq_sum_map_aux {α : Type*} {N : ℕ} (l : List α) (hl : l.length = N)
    (f : α → ℝ) :
    ∑ n : Fin N, f (l[n.val]'(hl ▸ n.isLt)) = (l.map f).sum := by
  subst hl
  have hof : (List.ofFn fun n : Fin l.length ↦ f l[n.val]) = l.map f := by
    conv_rhs => rw [← @List.ofFn_getElem α l]
    rw [List.map_ofFn]
    rfl
  rw [← hof, List.sum_ofFn]

private def listQAux {K N : ℕ} (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ)))
    (hl : l.length = N) : Fin N → PlanePos :=
  fun n ↦ (l[n.val]'(hl ▸ n.isLt)).1

private def listAAux {K N : ℕ} (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ)))
    (hl : l.length = N) : Fin K → Fin N → ℝ :=
  fun k n ↦ (l[n.val]'(hl ▸ n.isLt)).2.1 k

private def listPAux {K N : ℕ} (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ)))
    (hl : l.length = N) : Fin K → Fin N → ℝ :=
  fun k n ↦ (l[n.val]'(hl ▸ n.isLt)).2.2 k

private theorem list_slots_valid_aux {K N M : ℕ}
    (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ))) (hl : l.length = N)
    (hmem : ∀ x ∈ l, IsValidHoverMode M x.2.1 x.2.2) :
    (∀ n : Fin N, ∑ k : Fin K, listAAux l hl k n ≤ (M : ℝ)) ∧
    IsBinarySchedule (listAAux l hl) ∧
    (∀ k : Fin K, ∀ n : Fin N, 0 ≤ listPAux l hl k n) := by
  have hslot : ∀ n : Fin N,
      IsValidHoverMode M (fun k ↦ listAAux l hl k n) (fun k ↦ listPAux l hl k n) :=
    fun n ↦ hmem _ (List.getElem_mem _)
  refine ⟨fun n ↦ ?_, ?_, fun k n ↦ ?_⟩
  · have hv := hslot n; rw [isValidHoverMode_def] at hv; exact hv.1
  · rw [isBinarySchedule_def]; intro k n; have hv := hslot n; rw [isValidHoverMode_def] at hv
    exact hv.2.1 k
  · have hv := hslot n; rw [isValidHoverMode_def] at hv; exact hv.2.2 k

private theorem list_sum_approxSlotRate_aux {K N M : ℕ} {γ₀ α z : ℝ} (d : Fin K → PlanePos)
    (zSlot : Fin N → ℝ) (hz : ∀ n : Fin N, zSlot n = z)
    (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ))) (hl : l.length = N) (k : Fin K) :
    ∑ n : Fin N,
      approxSlotRate M γ₀ α d zSlot (listQAux l hl) (listAAux l hl) (listPAux l hl) k n =
      (l.map fun x ↦ stationarySlotRate M γ₀ α z d x.1 x.2.1 x.2.2 k).sum := by
  have hterm : ∀ n : Fin N,
      approxSlotRate M γ₀ α d zSlot (listQAux l hl) (listAAux l hl) (listPAux l hl) k n =
        stationarySlotRate M γ₀ α z d (l[n.val]'(hl ▸ n.isLt)).1
          (l[n.val]'(hl ▸ n.isLt)).2.1 (l[n.val]'(hl ▸ n.isLt)).2.2 k := by
    intro n
    simp [approxSlotRate_apply, stationarySlotRate_apply, hz n, listQAux, listAAux, listPAux]
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
  exact sum_fin_eq_sum_map_aux l hl (fun x ↦ stationarySlotRate M γ₀ α z d x.1 x.2.1 x.2.2 k)

private theorem list_sum_power_aux {K N : ℕ}
    (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ))) (hl : l.length = N) (k : Fin K) :
    ∑ n : Fin N, listPAux l hl k n = (l.map fun x ↦ x.2.2 k).sum :=
  sum_fin_eq_sum_map_aux l hl (fun x ↦ x.2.2 k)

private noncomputable def maxSlotRateAux {K Ω : ℕ} (M : ℕ) (γ₀ α z : ℝ) (d : Fin K → PlanePos)
    (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin Ω × Fin K)).Nonempty then
    (Finset.univ : Finset (Fin Ω × Fin K)).sup' h
      fun ⟨ω, k⟩ ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k
  else 0

private theorem maxSlotRateAux_nonneg {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T : ℝ}
    (hγ : 0 ≤ γ₀) (d : Fin K → PlanePos) (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ)
    (τ : Fin Ω → ℝ) (r : ℝ) (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r) :
    0 ≤ maxSlotRateAux M γ₀ α z d q a p := by
  by_cases hS : (Finset.univ : Finset (Fin Ω × Fin K)).Nonempty
  · rw [maxSlotRateAux, dite_eq_left hS]
    rcases hS with ⟨⟨ω₀, k₀⟩, hmem⟩
    rw [isFeasibleTimeSharingP2_def] at hts
    exact le_trans (stationarySlotRate_nonneg_aux hγ α z d (q ω₀) (hts.1 ω₀) k₀)
      (Finset.le_sup' (fun ⟨ω, k⟩ ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k) hmem)
  · rw [maxSlotRateAux, dite_eq_right hS]

private theorem le_maxSlotRateAux {K Ω : ℕ} (M : ℕ) (γ₀ α z : ℝ) (d : Fin K → PlanePos)
    (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) (ω : Fin Ω) (k : Fin K) :
    stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k ≤ maxSlotRateAux M γ₀ α z d q a p := by
  have hS : (Finset.univ : Finset (Fin Ω × Fin K)).Nonempty := ⟨(ω, k), Finset.mem_univ _⟩
  rw [maxSlotRateAux, dite_eq_left hS]
  exact Finset.le_sup' (fun ⟨ω', k'⟩ ↦ stationarySlotRate M γ₀ α z d (q ω') (a ω') (p ω') k')
    (Finset.mem_univ (ω, k))

/-- Augmenting a time-sharing ensemble with initial and final locations `qI, qF` assigned zero
hovering duration preserves feasibility, global optimality, and the max-min rate. -/
theorem endpoint_augmented_timeSharing_same_value {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T : ℝ}
    {d : Fin K → PlanePos} {q : Fin Ω → PlanePos} {a p : Fin Ω → Fin K → ℝ}
    {τ : Fin Ω → ℝ} {r : ℝ} (qI qF : PlanePos)
    (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r) :
    ∃ (qAug : Fin (Ω + 2) → PlanePos) (aAug pAug : Fin (Ω + 2) → Fin K → ℝ)
      (τAug : Fin (Ω + 2) → ℝ),
      qAug ⟨Ω, by omega⟩ = qI ∧
      qAug ⟨Ω + 1, by omega⟩ = qF ∧
      τAug ⟨Ω, by omega⟩ = 0 ∧
      τAug ⟨Ω + 1, by omega⟩ = 0 ∧
      IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d qAug aAug pAug τAug r ∧
      (IsOptimalTimeSharingP2 M γ₀ α z Pbar T d q a p τ r →
        IsOptimalTimeSharingP2 M γ₀ α z Pbar T d qAug aAug pAug τAug r) := by
  let qAug : Fin (Ω + 2) → PlanePos := fun i ↦
    if h : i.val < Ω then q ⟨i.val, h⟩ else if i.val = Ω then qI else qF
  let aAug : Fin (Ω + 2) → Fin K → ℝ := fun i ↦
    if h : i.val < Ω then a ⟨i.val, h⟩ else fun _ ↦ 0
  let pAug : Fin (Ω + 2) → Fin K → ℝ := fun i ↦
    if h : i.val < Ω then p ⟨i.val, h⟩ else fun _ ↦ 0
  let τAug : Fin (Ω + 2) → ℝ := fun i ↦
    if h : i.val < Ω then τ ⟨i.val, h⟩ else 0
  have hsum_aug : ∀ (f : Fin (Ω + 2) → ℝ), (∀ i : Fin (Ω + 2), ¬ i.val < Ω → f i = 0) →
      ∑ i : Fin (Ω + 2), f i = ∑ ω : Fin Ω, f ⟨ω.val, by omega⟩ := fun f hf0 ↦ by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    have h1 : f (Fin.natAdd Ω 0) = 0 := hf0 _ (by simp)
    have h2 : f (Fin.natAdd Ω 1) = 0 := hf0 _ (by simp)
    simp only [h1, h2, add_zero]; rfl
  have hts_copy := hts
  rw [isFeasibleTimeSharingP2_def] at hts_copy
  rcases hts_copy with ⟨hmodes, hτ_nonneg, hτ_sum, hrate, hpow⟩
  have hfeas : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d qAug aAug pAug τAug r := by
    rw [isFeasibleTimeSharingP2_def]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp [aAug, pAug]; split_ifs with hi
      · exact hmodes ⟨i.val, hi⟩
      · rw [isValidHoverMode_def]; exact ⟨by simp, fun _ ↦ Or.inl rfl, fun _ ↦ le_rfl⟩
    · dsimp [τAug]; split_ifs with hi
      · exact hτ_nonneg ⟨i.val, hi⟩
      · exact le_rfl
    · rw [hsum_aug τAug (fun i hi ↦ by simp [τAug, hi])]
      have hsub : (∑ ω : Fin Ω, τAug ⟨ω.val, by omega⟩) = ∑ ω : Fin Ω, τ ω :=
        Finset.sum_congr rfl fun ω _ ↦ by simp [τAug, ω.isLt]
      rw [hsub, hτ_sum]
    · have hterm : ∑ i : Fin (Ω + 2), τAug i *
          stationarySlotRate M γ₀ α z d (qAug i) (aAug i) (pAug i) k =
          ∑ ω : Fin Ω, τ ω * stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k := by
        rw [hsum_aug _ (fun i hi ↦ by simp [τAug, hi])]
        exact Finset.sum_congr rfl fun ω _ ↦ by simp [τAug, qAug, aAug, pAug, ω.isLt]
      rw [hterm]; exact hrate k
    · have hterm : ∑ i : Fin (Ω + 2), τAug i * pAug i k = ∑ ω : Fin Ω, τ ω * p ω k := by
        rw [hsum_aug _ (fun i hi ↦ by simp [τAug, hi])]
        exact Finset.sum_congr rfl fun ω _ ↦ by simp [τAug, pAug, ω.isLt]
      rw [hterm]; exact hpow k
  refine ⟨qAug, aAug, pAug, τAug, ?_, ?_, ?_, ?_, hfeas, fun hopt ↦ ?_⟩
  · simp [qAug]
  · simp [qAug]
  · simp [τAug]
  · simp [τAug]
  · rw [isOptimalTimeSharingP2_def] at hopt ⊢; exact ⟨hfeas, hopt.2⟩

/-- Waypoint sequence `q_I, q_0, ..., q_{Ω-1}, q_F` indexed by natural numbers `0 ≤ i ≤ Ω + 1`. -/
def tourWaypoints {Ω : ℕ} (qI : PlanePos) (qHover : Fin Ω → PlanePos) (qF : PlanePos)
    (i : ℕ) : PlanePos :=
  if i = 0 then qI else if h : i - 1 < Ω then qHover ⟨i - 1, h⟩ else qF

theorem tourWaypoints_zero {Ω : ℕ} (qI : PlanePos) (qHover : Fin Ω → PlanePos) (qF : PlanePos) :
    tourWaypoints qI qHover qF 0 = qI := by rfl

@[simp, grind =]
theorem tourWaypoints_succ_lt {Ω : ℕ} (qI : PlanePos) (qHover : Fin Ω → PlanePos) (qF : PlanePos)
    (ω : Fin Ω) :
    tourWaypoints qI qHover qF (ω.val + 1) = qHover ω := by
  simp [tourWaypoints, ω.isLt]

@[simp, grind =]
theorem tourWaypoints_last {Ω : ℕ} (qI : PlanePos) (qHover : Fin Ω → PlanePos) (qF : PlanePos) :
    tourWaypoints qI qHover qF (Ω + 1) = qF := by
  simp [tourWaypoints]

/-- Total Euclidean tour distance from `q_I` sequentially through `q_0, ..., q_{Ω-1}` to `q_F`. -/
noncomputable def tourDist {Ω : ℕ} (qI : PlanePos) (qHover : Fin Ω → PlanePos)
    (qF : PlanePos) : ℝ :=
  ∑ j : Fin (Ω + 1),
    ‖tourWaypoints qI qHover qF (j.val + 1) - tourWaypoints qI qHover qF j.val‖

theorem tourDist_def {Ω : ℕ} (qI : PlanePos) (qHover : Fin Ω → PlanePos) (qF : PlanePos) :
    tourDist qI qHover qF =
      ∑ j : Fin (Ω + 1),
        ‖tourWaypoints qI qHover qF (j.val + 1) - tourWaypoints qI qHover qF j.val‖ := by rfl

theorem tourDist_nonneg {Ω : ℕ} (qI : PlanePos) (qHover : Fin Ω → PlanePos) (qF : PlanePos) :
    0 ≤ tourDist qI qHover qF :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private def ValidStepPath (Vh : ℝ) : List PlanePos → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => ‖y - x‖ ≤ Vh ∧ ValidStepPath Vh (y :: rest)

private theorem validStepPath_getElem {Vh : ℝ} : ∀ (l : List PlanePos),
    ValidStepPath Vh l → ∀ i (hi : i + 1 < l.length), ‖l[i + 1] - l[i]‖ ≤ Vh
  | [], _, _, hi => absurd hi (by simp)
  | [_], _, _, hi => absurd hi (by simp)
  | _ :: _ :: _, h, 0, _ => h.1
  | _ :: y :: rest, h, i + 1, hi => validStepPath_getElem (y :: rest) h.2 i (by simpa using hi)

private theorem getLastD_append {α : Type*} : ∀ (l₁ l₂ : List α) (d : α),
    (l₁ ++ l₂).getLastD d = l₂.getLastD (l₁.getLastD d)
  | [], _, _ => rfl
  | [_], [], _ => rfl
  | [_], _ :: _, _ => rfl
  | _ :: b :: rest, l₂, d => getLastD_append (b :: rest) l₂ d

private theorem getLastD_eq_getElem {α : Type*} : ∀ (l : List α) (d : α) (h : 0 < l.length),
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt h Nat.one_pos)
  | [], _, h => absurd h (Nat.lt_irrefl 0)
  | [_], _, _ => rfl
  | _ :: b :: rest, d, _ => getLastD_eq_getElem (b :: rest) d (by simp)

private theorem getLastD_replicate {α : Type*} (x : α) :
    ∀ n : ℕ, (List.replicate n x).getLastD x = x
  | 0 => rfl
  | 1 => rfl
  | n + 2 => getLastD_replicate x (n + 1)

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

private theorem validStepPath_append {Vh : ℝ} :
    ∀ (l₁ l₂ : List PlanePos) (d : PlanePos),
      ValidStepPath Vh l₁ → ValidStepPath Vh (l₁.getLastD d :: l₂) →
      ValidStepPath Vh (l₁ ++ l₂)
  | [], l₂, _, _, h₂ => by cases l₂ with | nil => trivial | cons _ _ => exact h₂.2
  | [_], _, _, _, h₂ => h₂
  | _ :: b :: rest, l₂, d, h₁, h₂ => ⟨h₁.1, validStepPath_append (b :: rest) l₂ d h₁.2 h₂⟩

private theorem validStepPath_replicate {Vh : ℝ} (hVh : 0 ≤ Vh) (p : PlanePos) :
    ∀ m : ℕ, ValidStepPath Vh (p :: List.replicate m p)
  | 0 => trivial
  | m + 1 => ⟨by simpa using hVh, validStepPath_replicate hVh p m⟩

private def interpWalk {K : ℕ} (cur step : PlanePos) :
    ℕ → List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ))
  | 0 => []
  | n + 1 => (cur + step, (fun _ ↦ 0), (fun _ ↦ 0)) :: interpWalk (cur + step) step n

private theorem length_interpWalk {K : ℕ} (cur step : PlanePos) :
    ∀ n : ℕ, (interpWalk (K := K) cur step n).length = n
  | 0 => rfl
  | n + 1 => by simp [interpWalk, length_interpWalk (cur + step) step n]

private theorem sum_map_interpWalk {K : ℕ} (f : PlanePos × (Fin K → ℝ) × (Fin K → ℝ) → ℝ)
    (hf0 : ∀ q₀ : PlanePos, f (q₀, (fun _ ↦ 0), (fun _ ↦ 0)) = 0) (cur step : PlanePos) :
    ∀ n : ℕ, ((interpWalk cur step n).map f).sum = 0
  | 0 => rfl
  | n + 1 => by simp [interpWalk, hf0, sum_map_interpWalk f hf0 (cur + step) step n]

private theorem mem_interpWalk {K : ℕ} (cur step : PlanePos) :
    ∀ (n : ℕ) (y : PlanePos × (Fin K → ℝ) × (Fin K → ℝ)),
      y ∈ interpWalk (K := K) cur step n → y.2.1 = (fun _ ↦ 0) ∧ y.2.2 = (fun _ ↦ 0)
  | 0, _, hy => by simp [interpWalk] at hy
  | n + 1, y, hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨rfl, rfl⟩
      · exact mem_interpWalk (cur + step) step n y hy'

private theorem validStepPath_interpWalk {K : ℕ} {Vh : ℝ} (cur step : PlanePos)
    (hstep : ‖step‖ ≤ Vh) :
    ∀ n : ℕ, ValidStepPath Vh (cur :: (interpWalk (K := K) cur step n).map Prod.fst) ∧
      (cur :: (interpWalk (K := K) cur step n).map Prod.fst).getLastD cur =
        cur + (n : ℝ) • step
  | 0 => ⟨trivial, by simp [interpWalk]⟩
  | n + 1 => by
      obtain ⟨ih1, ih2⟩ := validStepPath_interpWalk (cur + step) step hstep n
      refine ⟨⟨by simpa [interpWalk] using hstep, ih1⟩, ?_⟩
      change
        ((cur + step) :: (interpWalk (K := K) (cur + step) step n).map Prod.fst).getLastD cur = _
      have hlast :
          ((cur + step) :: (interpWalk (K := K) (cur + step) step n).map Prod.fst).getLastD cur =
            ((cur + step) :: (interpWalk (K := K) (cur + step) step n).map Prod.fst).getLastD
              (cur + step) := by
        cases (interpWalk (K := K) (cur + step) step n).map Prod.fst <;> rfl
      rw [hlast, ih2, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        add_comm ((n : ℝ) • step) step, add_assoc]

private noncomputable def legWalk {K : ℕ} (Vh : ℝ) (A B : PlanePos) :
    List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ)) :=
  let s := Nat.ceil (‖B - A‖ / Vh)
  interpWalk A (((1 : ℝ) / (s : ℝ)) • (B - A)) s

private theorem validStepPath_legWalk {K : ℕ} {Vh : ℝ} (hVh : 0 < Vh) (A B : PlanePos) :
    ValidStepPath Vh (A :: (legWalk (K := K) Vh A B).map Prod.fst) ∧
      (A :: (legWalk (K := K) Vh A B).map Prod.fst).getLastD A = B := by
  dsimp [legWalk]
  set s := Nat.ceil (‖B - A‖ / Vh)
  have hs_ge : ‖B - A‖ / Vh ≤ (s : ℝ) := Nat.le_ceil _
  by_cases hs0 : s = 0
  · have hnorm0 : ‖B - A‖ ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_right (by simpa [hs0] using hs_ge) hVh.le
      rwa [div_mul_cancel₀ _ hVh.ne', zero_mul] at h1
    have hAB : A = B := (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)).symm
    have hw := validStepPath_interpWalk (K := K) A (((1 : ℝ) / (s : ℝ)) • (B - A))
      (by simp only [hs0, Nat.cast_zero, div_zero, zero_smul, norm_zero]; exact hVh.le) s
    refine ⟨hw.1, ?_⟩
    rw [hw.2, hs0, Nat.cast_zero, zero_smul, add_zero, hAB]
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hstep : ‖((1 : ℝ) / (s : ℝ)) • (B - A)‖ ≤ Vh := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hs_pos.le), one_div,
        inv_mul_eq_div, div_le_iff₀ hs_pos]
      have h1 := (div_le_iff₀ hVh).mp hs_ge
      linarith [show Vh * (s : ℝ) = (s : ℝ) * Vh by ring]
    have hw := validStepPath_interpWalk (K := K) A (((1 : ℝ) / (s : ℝ)) • (B - A)) hstep s
    refine ⟨hw.1, ?_⟩
    rw [hw.2, ← mul_smul, mul_one_div_cancel hs_pos.ne', one_smul, add_sub_cancel]

private noncomputable def tourLegList {K Ω : ℕ} (Vh : ℝ) (qI : PlanePos)
    (qHover : Fin Ω → PlanePos) (aHover pHover : Fin Ω → Fin K → ℝ) (qF : PlanePos)
    (m : Fin Ω → ℕ) : ℕ → List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ))
  | 0 => []
  | k + 1 =>
    let A := tourWaypoints qI qHover qF k
    let B := tourWaypoints qI qHover qF (k + 1)
    let hov := if hk : k < Ω then
      List.replicate (m ⟨k, hk⟩) (qHover ⟨k, hk⟩, aHover ⟨k, hk⟩, pHover ⟨k, hk⟩) else []
    tourLegList Vh qI qHover aHover pHover qF m k ++ legWalk Vh A B ++ hov

private theorem validStepPath_tourLegList {K Ω : ℕ} {Vh : ℝ} (hVh : 0 < Vh) (qI : PlanePos)
    (qHover : Fin Ω → PlanePos) (aHover pHover : Fin Ω → Fin K → ℝ) (qF : PlanePos)
    (m : Fin Ω → ℕ) :
    ∀ k : ℕ,
      ValidStepPath Vh (qI :: (tourLegList Vh qI qHover aHover pHover qF m k).map Prod.fst) ∧
      (qI :: (tourLegList Vh qI qHover aHover pHover qF m k).map Prod.fst).getLastD qI =
        tourWaypoints qI qHover qF k
  | 0 => ⟨trivial, rfl⟩
  | k + 1 => by
    obtain ⟨ih_path, ih_last⟩ := validStepPath_tourLegList hVh qI qHover aHover pHover qF m k
    let A := tourWaypoints qI qHover qF k
    let B := tourWaypoints qI qHover qF (k + 1)
    obtain ⟨hleg_path, hleg_last⟩ := validStepPath_legWalk (K := K) hVh A B
    have h1_path : ValidStepPath Vh
        (qI :: (tourLegList Vh qI qHover aHover pHover qF m k ++ legWalk Vh A B).map Prod.fst) := by
      rw [List.map_append, ← List.cons_append]
      exact validStepPath_append _ _ qI ih_path (by rw [ih_last]; exact hleg_path)
    have h1_last :
        (qI :: (tourLegList Vh qI qHover aHover pHover qF m k ++
          legWalk Vh A B).map Prod.fst).getLastD qI = B := by
      rw [List.map_append, ← List.cons_append, getLastD_append, ih_last]
      have hcons : ((legWalk (K := K) Vh A B).map Prod.fst).getLastD A =
          (A :: (legWalk (K := K) Vh A B).map Prod.fst).getLastD A := by
        cases (legWalk (K := K) Vh A B).map Prod.fst <;> rfl
      rw [hcons]; exact hleg_last
    change ValidStepPath Vh
      (qI :: (tourLegList Vh qI qHover aHover pHover qF m k ++ legWalk Vh A B ++
        (if hk : k < Ω then
          List.replicate (m ⟨k, hk⟩) (qHover ⟨k, hk⟩, aHover ⟨k, hk⟩, pHover ⟨k, hk⟩) else [])).map
          Prod.fst) ∧
      (qI :: (tourLegList Vh qI qHover aHover pHover qF m k ++ legWalk Vh A B ++
        (if hk : k < Ω then
          List.replicate (m ⟨k, hk⟩) (qHover ⟨k, hk⟩, aHover ⟨k, hk⟩, pHover ⟨k, hk⟩) else [])).map
          Prod.fst).getLastD qI = B
    by_cases hk : k < Ω
    · have hwp : B = qHover ⟨k, hk⟩ := tourWaypoints_succ_lt qI qHover qF ⟨k, hk⟩
      have hhov_map : (if hk' : k < Ω then List.replicate (m ⟨k, hk'⟩)
          (qHover ⟨k, hk'⟩, aHover ⟨k, hk'⟩, pHover ⟨k, hk'⟩) else []).map Prod.fst =
          List.replicate (m ⟨k, hk⟩) B := by
        rw [dite_eq_left hk, List.map_replicate, hwp]
      rw [List.map_append, ← List.cons_append, hhov_map]
      refine ⟨validStepPath_append _ _ qI h1_path
        (by rw [h1_last]; exact validStepPath_replicate hVh.le B _), ?_⟩
      rw [getLastD_append, h1_last, getLastD_replicate]
    · rw [dite_eq_right hk, List.append_nil]; exact ⟨h1_path, h1_last⟩

private theorem length_tourLegList {K Ω : ℕ} (Vh : ℝ) (qI : PlanePos)
    (qHover : Fin Ω → PlanePos) (aHover pHover : Fin Ω → Fin K → ℝ) (qF : PlanePos)
    (m : Fin Ω → ℕ) :
    ∀ k : ℕ, (tourLegList Vh qI qHover aHover pHover qF m k).length =
      (∑ j ∈ Finset.range k,
        Nat.ceil (‖tourWaypoints qI qHover qF (j + 1) - tourWaypoints qI qHover qF j‖ / Vh)) +
      (∑ j ∈ Finset.range k, if h : j < Ω then m ⟨j, h⟩ else 0)
  | 0 => by simp [tourLegList]
  | k + 1 => by
    have ih := length_tourLegList Vh qI qHover aHover pHover qF m k
    dsimp [tourLegList, legWalk]
    rw [List.length_append, List.length_append, length_interpWalk, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hk : k < Ω
    · simp only [dite_eq_left hk, List.length_replicate]; ring
    · simp only [dite_eq_right hk, List.length_nil]; ring

private theorem sum_map_tourLegList {K Ω : ℕ} (Vh : ℝ) (qI : PlanePos)
    (qHover : Fin Ω → PlanePos) (aHover pHover : Fin Ω → Fin K → ℝ) (qF : PlanePos)
    (m : Fin Ω → ℕ) (f : PlanePos × (Fin K → ℝ) × (Fin K → ℝ) → ℝ)
    (hf0 : ∀ q₀ : PlanePos, f (q₀, (fun _ ↦ 0), (fun _ ↦ 0)) = 0) :
    ∀ k : ℕ, ((tourLegList Vh qI qHover aHover pHover qF m k).map f).sum =
      ∑ j ∈ Finset.range k,
        if h : j < Ω then (m ⟨j, h⟩ : ℝ) * f (qHover ⟨j, h⟩, aHover ⟨j, h⟩, pHover ⟨j, h⟩) else 0
  | 0 => by simp [tourLegList]
  | k + 1 => by
    have ih := sum_map_tourLegList Vh qI qHover aHover pHover qF m f hf0 k
    dsimp [tourLegList, legWalk]
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, ih,
      sum_map_interpWalk f hf0, add_zero, Finset.sum_range_succ]
    by_cases hk : k < Ω
    · simp only [dite_eq_left hk, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    · simp only [dite_eq_right hk, List.map_nil, List.sum_nil]

private theorem sum_ceil_le_ceil_sum_add {Ω : ℕ} {Vh : ℝ} (hVh : 0 < Vh) (qI : PlanePos)
    (qHover : Fin Ω → PlanePos) (qF : PlanePos) :
    ∑ j : Fin (Ω + 1),
      Nat.ceil (‖tourWaypoints qI qHover qF (j.val + 1) -
        tourWaypoints qI qHover qF j.val‖ / Vh) ≤
      Nat.ceil (tourDist qI qHover qF / Vh) + Ω := by
  have hlt_real :
      (∑ j : Fin (Ω + 1),
        (Nat.ceil (‖tourWaypoints qI qHover qF (j.val + 1) -
          tourWaypoints qI qHover qF j.val‖ / Vh) : ℝ)) <
      (Nat.ceil (tourDist qI qHover qF / Vh) : ℝ) + (Ω : ℝ) + 1 := by
    have hterm : ∀ j : Fin (Ω + 1),
        (Nat.ceil (‖tourWaypoints qI qHover qF (j.val + 1) -
          tourWaypoints qI qHover qF j.val‖ / Vh) : ℝ) <
          ‖tourWaypoints qI qHover qF (j.val + 1) -
            tourWaypoints qI qHover qF j.val‖ / Vh + 1 := fun j ↦
      Nat.ceil_lt_add_one (div_nonneg (norm_nonneg _) hVh.le)
    calc
      ∑ j : Fin (Ω + 1),
          (Nat.ceil (‖tourWaypoints qI qHover qF (j.val + 1) -
            tourWaypoints qI qHover qF j.val‖ / Vh) : ℝ)
          < ∑ j : Fin (Ω + 1),
              (‖tourWaypoints qI qHover qF (j.val + 1) -
                tourWaypoints qI qHover qF j.val‖ / Vh + 1) :=
            Finset.sum_lt_sum (fun j _ ↦ (hterm j).le) ⟨0, Finset.mem_univ 0, hterm 0⟩
      _ = tourDist qI qHover qF / Vh + ((Ω : ℝ) + 1) := by
            rw [Finset.sum_add_distrib, tourDist_def, ← Finset.sum_div]; simp
      _ ≤ (Nat.ceil (tourDist qI qHover qF / Vh) : ℝ) + (Ω : ℝ) + 1 := by
            linarith [Nat.le_ceil (tourDist qI qHover qF / Vh)]
  have hnat_lt :
      ((∑ j : Fin (Ω + 1),
        Nat.ceil (‖tourWaypoints qI qHover qF (j.val + 1) -
          tourWaypoints qI qHover qF j.val‖ / Vh) : ℕ) : ℝ) <
      ((Nat.ceil (tourDist qI qHover qF / Vh) + Ω + 1 : ℕ) : ℝ) := by
    push_cast; exact hlt_real
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hnat_lt)

/-- Constructive asymptotic optimality of `(P1)` relative to time-sharing `(P2)`: for any time
horizon `N ≥ ⌈D_tour / (v_h δ)⌉ + Ω + 1`, the hover-and-fly trajectory allocates `transitSlots`
slots to moving between `q_I, q_0, ..., q_{Ω-1}, q_F` and the remaining slots to rounded hovering,
achieving `(P1)` feasibility at rate at least `((N - transitSlots) / N) r_TS - (Ω / N) r_max`. -/
theorem asymptotic_optimality_P1_of_large_T_or_speed {K N Ω : ℕ} [NeZero N]
    (cfg : SystemConfig K N) {z T0 vh δ rMax rTS : ℝ}
    (hγ : 0 ≤ cfg.γ₀) (hz : ∀ n : Fin N, cfg.z n = z)
    (hT0 : 0 < T0) (hvh : 0 < vh) (hδ : 0 < δ)
    (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (aHover pHover : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ)
    (hts : IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z cfg.Pbar T0 cfg.d
      qHover aHover pHover τ rTS)
    (hrMax : ∀ ω : Fin Ω, ∀ k : Fin K,
      stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k ≤ rMax)
    (hN_bound : Nat.ceil (tourDist qI qHover qF / (vh * δ)) + Ω + 1 ≤ N) :
    ∃ (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (transitSlots : ℕ),
      transitSlots ≤ Nat.ceil (tourDist qI qHover qF / (vh * δ)) + Ω + 1 ∧
      transitSlots ≤ N ∧
      IsFeasibleP1 cfg (vh * δ) qI qF q a p
        (((N - transitSlots : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * rMax) := by
  have hts_copy := hts
  rw [isFeasibleTimeSharingP2_def] at hts_copy
  rcases hts_copy with ⟨hmodes, hτ_nonneg, hτ_sum, hrate, hpow⟩
  let Vh : ℝ := vh * δ
  have hVh : 0 < Vh := mul_pos hvh hδ
  let s_sum : ℕ := ∑ j : Fin (Ω + 1),
    Nat.ceil (‖tourWaypoints qI qHover qF (j.val + 1) - tourWaypoints qI qHover qF j.val‖ / Vh)
  let transitSlots : ℕ := 1 + s_sum
  have htransit_le : transitSlots ≤ Nat.ceil (tourDist qI qHover qF / Vh) + Ω + 1 := by
    have hceil := sum_ceil_le_ceil_sum_add hVh qI qHover qF; dsimp [transitSlots, s_sum]; omega
  have htransit_N : transitSlots ≤ N := le_trans htransit_le hN_bound
  let Nhov : ℕ := N - transitSlots
  let m : Fin Ω → ℕ := fun ω ↦ Nat.floor ((Nhov : ℝ) * τ ω / T0)
  have hm_le : ∀ ω : Fin Ω, (m ω : ℝ) ≤ (Nhov : ℝ) * τ ω / T0 := fun ω ↦
    Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hτ_nonneg ω)) hT0.le)
  have hm_lt : ∀ ω : Fin Ω, (Nhov : ℝ) * τ ω / T0 - 1 < (m ω : ℝ) := fun ω ↦ by
    have h1 := Nat.lt_floor_add_one ((Nhov : ℝ) * τ ω / T0); dsimp [m]; linarith
  have hm_sum_le : ∑ ω : Fin Ω, m ω ≤ Nhov := by
    have hreal : (∑ ω : Fin Ω, (m ω : ℝ)) ≤ (Nhov : ℝ) := calc
      ∑ ω : Fin Ω, (m ω : ℝ) ≤ ∑ ω : Fin Ω, (Nhov : ℝ) * τ ω / T0 :=
        Finset.sum_le_sum fun ω _ ↦ hm_le ω
      _ = ((Nhov : ℝ) / T0) * ∑ ω : Fin Ω, τ ω := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
      _ = (Nhov : ℝ) := by rw [hτ_sum]; field_simp [hT0.ne']
    exact_mod_cast hreal
  let idle : ℕ := Nhov - ∑ ω : Fin Ω, m ω
  let tail := tourLegList Vh qI qHover aHover pHover qF m (Ω + 1) ++
    List.replicate idle (qF, (fun _ : Fin K ↦ (0 : ℝ)), (fun _ : Fin K ↦ (0 : ℝ)))
  let full := (qI, (fun _ : Fin K ↦ (0 : ℝ)), (fun _ : Fin K ↦ (0 : ℝ))) :: tail
  have hlen_full : full.length = N := by
    dsimp [full, tail]
    rw [List.length_append, length_tourLegList, List.length_replicate]
    have h1 : (∑ j ∈ Finset.range (Ω + 1),
        Nat.ceil (‖tourWaypoints qI qHover qF (j + 1) - tourWaypoints qI qHover qF j‖ / Vh)) =
        s_sum := by rw [← Fin.sum_univ_eq_sum_range]
    have h2 : (∑ j ∈ Finset.range (Ω + 1), if h : j < Ω then m ⟨j, h⟩ else 0) =
        ∑ ω : Fin Ω, m ω := by
      rw [Finset.sum_range_succ, dite_eq_right (lt_irrefl Ω), add_zero,
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun ω _ ↦ by simp [ω.isLt]
    rw [h1, h2]
    dsimp [idle, Nhov, transitSlots]; omega
  have hidle_valid :
      IsValidHoverMode cfg.M (fun _ : Fin K ↦ (0 : ℝ)) (fun _ : Fin K ↦ (0 : ℝ)) := by
    rw [isValidHoverMode_def]; exact ⟨by simp, fun _ ↦ Or.inl rfl, fun _ ↦ le_rfl⟩
  have hv := list_slots_valid_aux full hlen_full fun x hx ↦ by
    dsimp [full, tail] at hx
    rcases List.mem_cons.mp hx with rfl | hmem_tail
    · exact hidle_valid
    · rcases List.mem_append.mp hmem_tail with hleg | hrep
      · have hmem_fn : ∀ k : ℕ, ∀ y ∈ tourLegList Vh qI qHover aHover pHover qF m k,
            IsValidHoverMode cfg.M y.2.1 y.2.2 := by
          intro k
          induction k with
          | zero => simp [tourLegList]
          | succ k ih =>
            intro y hy; dsimp [tourLegList, legWalk] at hy
            rw [List.mem_append, List.mem_append] at hy
            rcases hy with (hy | hy) | hy
            · exact ih y hy
            · obtain ⟨ha0, hp0⟩ := mem_interpWalk _ _ _ y hy
              rw [ha0, hp0]; exact hidle_valid
            · by_cases hk : k < Ω
              · rw [dite_eq_left hk, List.mem_replicate] at hy; rw [hy.2]; exact hmodes ⟨k, hk⟩
              · rw [dite_eq_right hk] at hy; simp at hy
        exact hmem_fn (Ω + 1) _ hleg
      · rw [(List.mem_replicate.mp hrep).2]; exact hidle_valid
  have hfull_sum : ∀ (f : PlanePos × (Fin K → ℝ) × (Fin K → ℝ) → ℝ),
      (∀ q₀ : PlanePos, f (q₀, (fun _ ↦ 0), (fun _ ↦ 0)) = 0) →
      (full.map f).sum = ∑ ω : Fin Ω, (m ω : ℝ) * f (qHover ω, aHover ω, pHover ω) := by
    intro f hf0
    dsimp [full, tail]
    rw [List.map_cons, List.sum_cons, hf0 qI, zero_add, List.map_append, List.sum_append,
      sum_map_tourLegList Vh qI qHover aHover pHover qF m f hf0 (Ω + 1),
      List.map_replicate, List.sum_replicate, nsmul_eq_mul, hf0 qF, mul_zero, add_zero,
      Finset.sum_range_succ, dite_eq_right (lt_irrefl Ω), add_zero, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [ω.isLt]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨listQAux full hlen_full, listAAux full hlen_full, listPAux full hlen_full,
    transitSlots, htransit_le, htransit_N, ?_⟩
  rw [isFeasibleP1_def]
  refine ⟨?_, ?_⟩
  · rw [isFeasibleP2_def]
    refine ⟨fun k ↦ ?_, hv.1, hv.2.1, fun k ↦ ?_, hv.2.2⟩
    · rw [approxAvgRate_apply, list_sum_approxSlotRate_aux cfg.d cfg.z hz full hlen_full k,
        hfull_sum _ (fun _ ↦ by simp [stationarySlotRate_apply])]
      have hsum_lb : (Nhov : ℝ) * rTS - (Ω : ℝ) * rMax ≤
          ∑ ω : Fin Ω, (m ω : ℝ) *
            stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k := by
        have hstep : ∀ ω : Fin Ω,
            ((Nhov : ℝ) * τ ω / T0) *
              stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k -
              rMax ≤
              (m ω : ℝ) *
                stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k :=
          fun ω ↦ by
            have hS_nn := stationarySlotRate_nonneg_aux hγ cfg.α z cfg.d (qHover ω) (hmodes ω) k
            have hmul := mul_le_mul_of_nonneg_right (by linarith [hm_lt ω] :
              (Nhov : ℝ) * τ ω / T0 - (m ω : ℝ) ≤ 1) hS_nn
            linarith [hrMax ω k]
        have hsum_step := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦ hstep ω
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum_step
        have hts_eq :
            (∑ ω : Fin Ω, ((Nhov : ℝ) * τ ω / T0) *
              stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k) =
            (Nhov : ℝ) * ((1 / T0) * ∑ ω : Fin Ω, τ ω *
              stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k) :=
          by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ ↦ by ring
        rw [hts_eq] at hsum_step
        linarith [mul_le_mul_of_nonneg_left (hrate k) (Nat.cast_nonneg Nhov)]
      have hNhov_eq : (Nhov : ℝ) = (N : ℝ) - (transitSlots : ℝ) := by
        dsimp [Nhov]; rw [Nat.cast_sub htransit_N]
      have hdiv := mul_le_mul_of_nonneg_left hsum_lb (div_nonneg zero_le_one hN_pos.le)
      linarith [show (1 / (N : ℝ)) * ((Nhov : ℝ) * rTS - (Ω : ℝ) * rMax) =
        (((N - transitSlots : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * rMax) by
          rw [hNhov_eq]; ring]
    · rw [list_sum_power_aux full hlen_full k, hfull_sum _ (fun _ ↦ rfl)]
      have hpow_le_ts : (1 / (N : ℝ)) * ∑ ω : Fin Ω, (m ω : ℝ) * pHover ω k ≤
          (1 / T0) * ∑ ω : Fin Ω, τ ω * pHover ω k := by
        have hsum_le : ∑ ω : Fin Ω, (m ω : ℝ) * pHover ω k ≤
            ((N : ℝ) / T0) * ∑ ω : Fin Ω, τ ω * pHover ω k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          have hp_nn : 0 ≤ pHover ω k := by
            have hvω := hmodes ω; rw [isValidHoverMode_def] at hvω; exact hvω.2.2 k
          have hcoeff : (m ω : ℝ) ≤ (N : ℝ) * τ ω / T0 := by
            have h1 : (Nhov : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.sub_le N transitSlots)
            exact le_trans (hm_le ω) (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (hτ_nonneg ω)) hT0.le)
          calc
            (m ω : ℝ) * pHover ω k ≤ ((N : ℝ) * τ ω / T0) * pHover ω k :=
              mul_le_mul_of_nonneg_right hcoeff hp_nn
            _ = ((N : ℝ) / T0) * (τ ω * pHover ω k) := by ring
        calc
          (1 / (N : ℝ)) * ∑ ω : Fin Ω, (m ω : ℝ) * pHover ω k
              ≤ (1 / (N : ℝ)) * (((N : ℝ) / T0) * ∑ ω : Fin Ω, τ ω * pHover ω k) :=
                mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hN_pos.le)
          _ = (1 / T0) * ∑ ω : Fin Ω, τ ω * pHover ω k := by field_simp [hN_pos.ne']
      exact le_trans hpow_le_ts (hpow k)
  · rw [isSpeedEndpointFeasible_def]
    obtain ⟨htour_path, htour_last⟩ :=
      validStepPath_tourLegList hVh qI qHover aHover pHover qF m (Ω + 1)
    rw [tourWaypoints_last] at htour_last
    have hmap_full : full.map Prod.fst =
        (qI :: (tourLegList Vh qI qHover aHover pHover qF m (Ω + 1)).map Prod.fst) ++
          List.replicate idle qF := by
      dsimp [full, tail]; simp [List.map_append, List.map_replicate]
    have hpath_full : ValidStepPath Vh (full.map Prod.fst) := by
      rw [hmap_full]
      exact validStepPath_append _ _ qI htour_path
        (by rw [htour_last]; exact validStepPath_replicate hVh.le qF idle)
    have hlen_map : (full.map Prod.fst).length = N := by rw [List.length_map, hlen_full]
    refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
    · have hstep := validStepPath_getElem _ hpath_full n.val (by rw [hlen_map]; exact hn)
      simpa only [listQAux, List.getElem_map] using hstep
    · simp [listQAux, full]
    · have hlast_full : (full.map Prod.fst).getLastD qI = qF := by
        rw [hmap_full, getLastD_append, htour_last, getLastD_replicate]
      have hlast_idx := getLastD_eq_getElem (full.map Prod.fst) qI
        (by rw [hlen_map]; exact NeZero.pos N)
      rw [hlast_full] at hlast_idx
      have hidx_eq :
          (full.map Prod.fst)[N - 1]'(by
            rw [hlen_map]; exact Nat.sub_lt (NeZero.pos N) Nat.one_pos) = qF :=
        Eq.trans
          (getElem_congr_idx (full.map Prod.fst) (by omega)
            (by rw [hlen_map]; exact Nat.sub_lt (NeZero.pos N) Nat.one_pos)
            (Nat.sub_lt (by rw [hlen_map]; exact NeZero.pos N) Nat.one_pos))
          hlast_idx.symm
      simpa only [listQAux, List.getElem_map] using hidx_eq

/-- Asymptotic optimality as the time horizon `T = N * δ → ∞` for fixed maximum UAV speed
`v_h > 0` and slot duration `δ > 0`: for every `ε > 0`, all sufficiently large `N` admit a
feasible `(P1)` trajectory achieving rate at least `r_TS - ε`. -/
theorem asymptotic_optimality_P1_tendsto_T {K Ω : ℕ} (M : ℕ) {γ₀ α z Pbar T0 vh δ rTS : ℝ}
    (hγ : 0 ≤ γ₀) (hT0 : 0 < T0) (hvh : 0 < vh) (hδ : 0 < δ)
    (d : Fin K → PlanePos) (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (aHover pHover : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ)
    (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T0 d qHover aHover pHover τ rTS)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], ∀ (cfg : SystemConfig K N),
      cfg.M = M → cfg.γ₀ = γ₀ → cfg.α = α → cfg.Pbar = Pbar → cfg.d = d →
      (∀ n : Fin N, cfg.z n = z) →
      ∃ (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ),
        IsFeasibleP1 cfg (vh * δ) qI qF q a p (rTS - ε) := by
  let rMax := maxSlotRateAux M γ₀ α z d qHover aHover pHover
  have hrMax_nn := maxSlotRateAux_nonneg hγ d qHover aHover pHover τ rTS hts
  let Tbound : ℕ := Nat.ceil (tourDist qI qHover qF / (vh * δ)) + Ω + 1
  let C_err : ℝ := (Tbound : ℝ) * max 0 rTS + (Ω : ℝ) * rMax
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C_err / ε)
  refine ⟨max Tbound (max 1 N₁), fun N hN _ cfg hM hγeq hαeq hPeq hdeq hz ↦ ?_⟩
  have hTB_le : Tbound ≤ N := le_trans (le_max_left _ _) hN
  have h1N : 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₁_le : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h1N
  have hcfg_ts : IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z cfg.Pbar T0 cfg.d
      qHover aHover pHover τ rTS := by simpa only [hM, hγeq, hαeq, hPeq, hdeq] using hts
  have hrMax' : ∀ ω : Fin Ω, ∀ k : Fin K,
      stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k ≤
        rMax := fun ω k ↦ by
    simpa only [hM, hγeq, hαeq, hdeq] using le_maxSlotRateAux M γ₀ α z d qHover aHover pHover ω k
  obtain ⟨q, a, p, transitSlots, htr_le, _, hP1⟩ :=
    asymptotic_optimality_P1_of_large_T_or_speed cfg (hγeq ▸ hγ) hz hT0 hvh hδ qI qF
      qHover aHover pHover τ hcfg_ts hrMax' hTB_le
  have herr_lt : C_err / (N : ℝ) < ε := by
    have hlt : C_err / ε < (N : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN₁_le)
    have hCnn : 0 ≤ C_err := by dsimp [C_err]; positivity
    rw [div_lt_iff₀ hε] at hlt
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  have htr_real : (transitSlots : ℝ) ≤ (Tbound : ℝ) := by exact_mod_cast htr_le
  have hr_ge : rTS - ε ≤
      (((N - transitSlots : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * rMax) := by
    have hdiff : rTS - (((N - transitSlots : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * rMax) =
        ((transitSlots : ℝ) * rTS + (Ω : ℝ) * rMax) / (N : ℝ) := by field_simp [hN_pos.ne']; ring
    have hnum_le : (transitSlots : ℝ) * rTS + (Ω : ℝ) * rMax ≤ C_err := by
      dsimp [C_err]
      have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 rTS) (Nat.cast_nonneg transitSlots)
      have h2 := mul_le_mul_of_nonneg_right htr_real (le_max_left 0 rTS)
      linarith
    linarith [div_le_div_of_nonneg_right hnum_le hN_pos.le]
  refine ⟨q, a, p, ?_⟩
  rw [isFeasibleP1_def, isFeasibleP2_def] at hP1 ⊢
  rcases hP1 with ⟨⟨hr, hM', hbin, hp', hpn⟩, hsp⟩
  exact ⟨⟨fun k ↦ le_trans hr_ge (hr k), hM', hbin, hp', hpn⟩, hsp⟩

/-- High-speed asymptotic optimality of `(P1)`: (1) at any fixed `N ≥ Ω + 2` and `δ > 0`, once
`v_h` is large enough that `D_tour ≤ v_h * δ`, the hover-and-fly trajectory needs at most `Ω + 2`
transit slots and achieves rate at least `((N - (Ω + 2)) / N) r_TS - (Ω / N) r_max` (for
`r_TS ≥ 0`); (2) for any fixed horizon `T > 0` and `ε > 0`, under sufficiently fine time
discretization `δ = T / N` and sufficiently high speed `v_h`, `(P1)` achieves rate at least
`r_TS - ε`. -/
theorem asymptotic_optimality_P1_large_speed {K Ω : ℕ} (M : ℕ) {γ₀ α z Pbar T0 : ℝ}
    (hγ : 0 ≤ γ₀) (hT0 : 0 < T0)
    (d : Fin K → PlanePos) (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (aHover pHover : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ) {rTS rMax : ℝ}
    (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T0 d qHover aHover pHover τ rTS)
    (hrMax : ∀ ω : Fin Ω, ∀ k : Fin K,
      stationarySlotRate M γ₀ α z d (qHover ω) (aHover ω) (pHover ω) k ≤ rMax) :
    (∀ (N : ℕ) [NeZero N], Ω + 2 ≤ N → 0 ≤ rTS → ∀ {δ vh : ℝ}, 0 < δ → 0 < vh →
      tourDist qI qHover qF ≤ vh * δ →
      ∀ (cfg : SystemConfig K N),
        cfg.M = M → cfg.γ₀ = γ₀ → cfg.α = α → cfg.Pbar = Pbar → cfg.d = d →
        (∀ n : Fin N, cfg.z n = z) →
        ∃ (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ),
          IsFeasibleP1 cfg (vh * δ) qI qF q a p
            (((N - (Ω + 2 : ℕ) : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * rMax)) ∧
    (∀ {T ε : ℝ}, 0 < T → 0 < ε →
      ∃ (N₀ : ℕ) (vh₀ : ℝ), 0 < vh₀ ∧ ∀ N ≥ N₀, ∀ [NeZero N], ∀ {vh : ℝ}, vh₀ ≤ vh →
        ∀ (cfg : SystemConfig K N),
          cfg.M = M → cfg.γ₀ = γ₀ → cfg.α = α → cfg.Pbar = Pbar → cfg.d = d →
          (∀ n : Fin N, cfg.z n = z) →
          ∃ (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ),
            IsFeasibleP1 cfg (vh * (T / (N : ℝ))) qI qF q a p (rTS - ε)) := by
  constructor
  · intro N _ hN hr0 δ vh hδ hvh htour cfg hM hγeq hαeq hPeq hdeq hz
    have hceil_le : Nat.ceil (tourDist qI qHover qF / (vh * δ)) ≤ 1 :=
      Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact (div_le_one (mul_pos hvh hδ)).mpr htour)
    have hN_bound : Nat.ceil (tourDist qI qHover qF / (vh * δ)) + Ω + 1 ≤ N := by omega
    have hcfg_ts : IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z cfg.Pbar T0 cfg.d
        qHover aHover pHover τ rTS := by simpa only [hM, hγeq, hαeq, hPeq, hdeq] using hts
    have hrMax' : ∀ ω : Fin Ω, ∀ k : Fin K,
        stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k ≤
          rMax := by
      simpa only [hM, hγeq, hαeq, hdeq] using hrMax
    obtain ⟨q, a, p, transitSlots, htr_le, _, hP1⟩ :=
      asymptotic_optimality_P1_of_large_T_or_speed cfg (hγeq ▸ hγ) hz hT0 hvh hδ qI qF
        qHover aHover pHover τ hcfg_ts hrMax' hN_bound
    have htr_le_Ω2 : transitSlots ≤ Ω + 2 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hrate_cmp :
        ((N - (Ω + 2 : ℕ) : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * rMax ≤
          ((N - transitSlots : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * rMax := by
      have h1 : (N : ℝ) - (Ω + 2 : ℕ) ≤ (N : ℝ) - (transitSlots : ℝ) := by
        have : (transitSlots : ℝ) ≤ ((Ω + 2 : ℕ) : ℝ) := by exact_mod_cast htr_le_Ω2
        linarith
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hr0) hN_pos.le
      linarith [show ((N : ℝ) - ((Ω + 2 : ℕ) : ℝ)) * rTS / (N : ℝ) =
          ((N - ((Ω + 2 : ℕ) : ℝ)) / (N : ℝ)) * rTS by ring,
        show ((N : ℝ) - (transitSlots : ℝ)) * rTS / (N : ℝ) =
          ((N - (transitSlots : ℝ)) / (N : ℝ)) * rTS by ring]
    refine ⟨q, a, p, ?_⟩
    rw [isFeasibleP1_def, isFeasibleP2_def] at hP1 ⊢
    rcases hP1 with ⟨⟨hr, hM', hbin, hp', hpn⟩, hsp⟩
    exact ⟨⟨fun k ↦ le_trans hrate_cmp (hr k), hM', hbin, hp', hpn⟩, hsp⟩
  · intro T ε hT hε
    have hrMax_nn : 0 ≤ max 0 rMax := le_max_left 0 rMax
    let D : ℝ := tourDist qI qHover qF
    let R0 : ℝ := max 0 rTS
    let C_disc : ℝ := ((Ω + 2 : ℕ) : ℝ) * R0 + (Ω : ℝ) * max 0 rMax
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C_disc / ε)
    let N₀ : ℕ := max (2 * (Ω + 2)) (max 1 N₁)
    let vh₀ : ℝ := max 1 (max (4 * D / T) (2 * D * R0 / (T * ε)))
    refine ⟨N₀, vh₀, by positivity, fun N hN _ vh hvh cfg hM hγeq hαeq hPeq hdeq hz ↦ ?_⟩
    have h2Ω2 : 2 * (Ω + 2) ≤ N := le_trans (le_max_left _ _) hN
    have h1N : 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN₁_le : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h1N
    have hδ : 0 < T / (N : ℝ) := div_pos hT hN_pos
    have hvh_pos : 0 < vh := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hvh
    have hvh_4D : 4 * D / T ≤ vh := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hvh
    have hvh_eps : 2 * D * R0 / (T * ε) ≤ vh :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hvh
    have hD_nn : 0 ≤ D := tourDist_nonneg qI qHover qF
    have hfrac_le : D / (vh * T) ≤ 1 / 4 := by
      have h1 : 4 * D ≤ vh * T := (div_le_iff₀ hT).mp hvh_4D
      rw [div_le_div_iff₀ (mul_pos hvh_pos hT) (by norm_num)]; linarith
    have hratio_eq : D / (vh * (T / (N : ℝ))) = (N : ℝ) * (D / (vh * T)) := by
      field_simp [hvh_pos.ne', hT.ne', hN_pos.ne']
    have hceil_lt : (Nat.ceil (D / (vh * (T / (N : ℝ)))) : ℝ) < (N : ℝ) / 4 + 1 := by
      have h1 : (Nat.ceil (D / (vh * (T / (N : ℝ)))) : ℝ) <
          (N : ℝ) * (D / (vh * T)) + 1 := by
        rw [← hratio_eq]; exact Nat.ceil_lt_add_one (div_nonneg hD_nn (mul_pos hvh_pos hδ).le)
      have h2 : (N : ℝ) * (D / (vh * T)) ≤ (N : ℝ) / 4 := by
        have h3 := mul_le_mul_of_nonneg_left hfrac_le hN_pos.le
        linarith [show (N : ℝ) * (1 / 4 : ℝ) = (N : ℝ) / 4 by ring]
      linarith
    have hN_bound : Nat.ceil (D / (vh * (T / (N : ℝ)))) + Ω + 1 ≤ N := by
      have hΩ2_real : (Ω : ℝ) + 2 ≤ (N : ℝ) / 2 := by
        have h1 : ((2 * (Ω + 2) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2Ω2
        push_cast at h1; linarith
      have hsum_lt : ((Nat.ceil (D / (vh * (T / (N : ℝ)))) + Ω + 1 : ℕ) : ℝ) <
          ((N + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hsum_lt)
    have hcfg_ts : IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z cfg.Pbar T0 cfg.d
        qHover aHover pHover τ rTS := by simpa only [hM, hγeq, hαeq, hPeq, hdeq] using hts
    have hrMax' : ∀ ω : Fin Ω, ∀ k : Fin K,
        stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (qHover ω) (aHover ω) (pHover ω) k ≤
          max 0 rMax := fun ω k ↦
      le_trans (by simpa only [hM, hγeq, hαeq, hdeq] using hrMax ω k) (le_max_right 0 rMax)
    obtain ⟨q, a, p, transitSlots, htr_le, _, hP1⟩ :=
      asymptotic_optimality_P1_of_large_T_or_speed cfg (hγeq ▸ hγ) hz hT0 hvh_pos hδ qI qF
        qHover aHover pHover τ hcfg_ts hrMax' hN_bound
    have htr_real : (transitSlots : ℝ) ≤ (N : ℝ) * (D / (vh * T)) + ((Ω + 2 : ℕ) : ℝ) := by
      have htr_cast : (transitSlots : ℝ) ≤
          (Nat.ceil (D / (vh * (T / (N : ℝ)))) : ℝ) + (Ω : ℝ) + 1 := by
        exact_mod_cast htr_le
      have hceil_bd : (Nat.ceil (D / (vh * (T / (N : ℝ)))) : ℝ) <
          (N : ℝ) * (D / (vh * T)) + 1 := by
        rw [← hratio_eq]; exact Nat.ceil_lt_add_one (div_nonneg hD_nn (mul_pos hvh_pos hδ).le)
      push_cast; linarith
    have hterm1 : (D / (vh * T)) * R0 ≤ ε / 2 := by
      have h1 : 2 * D * R0 ≤ vh * (T * ε) := (div_le_iff₀ (mul_pos hT hε)).mp hvh_eps
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hvh_pos hT) two_pos]; linarith
    have hterm2 : C_disc / (N : ℝ) ≤ ε / 2 := by
      have hlt : 2 * C_disc / ε < (N : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN₁_le)
      have hC_nn : 0 ≤ C_disc := by dsimp [C_disc]; positivity
      have h1 : 2 * C_disc < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
      rw [div_le_div_iff₀ hN_pos two_pos]; linarith
    have herr_le : ((transitSlots : ℝ) * rTS + (Ω : ℝ) * max 0 rMax) / (N : ℝ) ≤ ε := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 rTS) (Nat.cast_nonneg transitSlots)
      have h2 := mul_le_mul_of_nonneg_right htr_real (le_max_left 0 rTS)
      have hnum : (transitSlots : ℝ) * rTS + (Ω : ℝ) * max 0 rMax ≤
          (N : ℝ) * ((D / (vh * T)) * R0) + C_disc := by dsimp [C_disc]; linarith
      have hdiv := div_le_div_of_nonneg_right hnum hN_pos.le
      have hsplit : ((N : ℝ) * ((D / (vh * T)) * R0) + C_disc) / (N : ℝ) =
          (D / (vh * T)) * R0 + C_disc / (N : ℝ) := by field_simp [hN_pos.ne']
      linarith
    have hr_ge : rTS - ε ≤
        (((N - transitSlots : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * max 0 rMax) := by
      have hdiff :
          rTS - (((N - transitSlots : ℝ) / (N : ℝ)) * rTS - ((Ω : ℝ) / (N : ℝ)) * max 0 rMax) =
            ((transitSlots : ℝ) * rTS + (Ω : ℝ) * max 0 rMax) / (N : ℝ) := by
        field_simp [hN_pos.ne']; ring
      linarith
    refine ⟨q, a, p, ?_⟩
    rw [isFeasibleP1_def, isFeasibleP2_def] at hP1 ⊢
    rcases hP1 with ⟨⟨hr, hM', hbin, hp', hpn⟩, hsp⟩
    exact ⟨⟨fun k ↦ le_trans hr_ge (hr k), hM', hbin, hp', hpn⟩, hsp⟩

end Papers.arxiv_2002_09849
