module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15094.MostPaths
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Literal Copying Typo in Theorem 3.1

In `main.tex:243`, Theorem 3.1 states the good-set mass bound as
`π(Ω_G) ≥ 1 - 3 a² ρ̃ θ π(Ω_θ)` instead of Crosson–Harrow's `1 - 3 a² ρ̃ π̃(Ω_θ)`. This module
constructs an explicit 7-state lazy reversible Metropolis chain pair on the path graph
`0 - 1 - 2 - 3 - 4 - 5 - 6` satisfying every hypothesis of Theorem 3.1 (`3 a² ρ̃ π̃(Ω_θ) < 1`),
for which every subset `G` satisfying the literal bound and every canonical path system on `G`
violates the claimed congestion bound `16 max (P̃/P) a² ρ̃ θ⁻¹`.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators ENNReal Cslib.Probability.PMF

private def pathAdj (x y : Fin 7) : Prop :=
  x.val + 1 = y.val ∨ y.val + 1 = x.val

private instance : DecidableRel pathAdj := fun x y ↦
  inferInstanceAs (Decidable (x.val + 1 = y.val ∨ y.val + 1 = x.val))

private noncomputable def pathMetropolisOff (w : Fin 7 → ℝ) (x y : Fin 7) : ℝ :=
  if pathAdj x y then (1 / 4 : ℝ) * min 1 (w y / w x) else 0

private theorem pathMetropolisOff_nonneg {w : Fin 7 → ℝ} (hw : ∀ x, 0 < w x) (x y : Fin 7) :
    0 ≤ pathMetropolisOff w x y := by
  dsimp only [pathMetropolisOff]
  split_ifs
  · exact mul_nonneg (by norm_num) (le_min zero_le_one (div_nonneg (hw y).le (hw x).le))
  · exact le_rfl

private theorem pathMetropolisOff_sum_le_half {w : Fin 7 → ℝ} (hw : ∀ x, 0 < w x) (x : Fin 7) :
    ∑ y ∈ Finset.univ.erase x, pathMetropolisOff w x y ≤ 1 / 2 := by
  have hle : ∀ y : Fin 7, pathMetropolisOff w x y ≤ if pathAdj x y then 1 / 4 else 0 := by
    intro y; dsimp only [pathMetropolisOff]
    split_ifs
    · have : min 1 (w y / w x) ≤ 1 := min_le_left _ _
      linarith
    · exact le_rfl
  calc ∑ y ∈ Finset.univ.erase x, pathMetropolisOff w x y
      ≤ ∑ y : Fin 7, pathMetropolisOff w x y :=
        Finset.sum_le_univ_sum_of_nonneg fun y ↦ pathMetropolisOff_nonneg hw x y
    _ ≤ ∑ y : Fin 7, (if pathAdj x y then (1 / 4 : ℝ) else 0) := Finset.sum_le_sum fun y _ ↦ hle y
    _ ≤ 1 / 2 := by rw [Fin.sum_univ_seven]; fin_cases x <;> norm_num [pathAdj]

private theorem pathMetropolisChain_sum_one {w : Fin 7 → ℝ} (hw : ∀ x, 0 < w x) (x : Fin 7) :
    ∑ y : Fin 7, ENNReal.ofReal (if y = x then
      1 - ∑ z ∈ Finset.univ.erase x, pathMetropolisOff w x z
    else pathMetropolisOff w x y) = 1 := by
  have hdiag_nn : 0 ≤ 1 - ∑ z ∈ Finset.univ.erase x, pathMetropolisOff w x z := by
    linarith [pathMetropolisOff_sum_le_half hw x]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by
    split_ifs
    · exact hdiag_nn
    · exact pathMetropolisOff_nonneg hw x y)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left rfl]
  have hrest :
      ∑ y ∈ Finset.univ.erase x,
        (if y = x then 1 - ∑ z ∈ Finset.univ.erase x, pathMetropolisOff w x z
        else pathMetropolisOff w x y) =
      ∑ y ∈ Finset.univ.erase x, pathMetropolisOff w x y :=
    Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.ne_of_mem_erase hy)
  rw [hrest, sub_add_cancel, ENNReal.ofReal_one]

private noncomputable def pathMetropolisPMF (w : Fin 7 → ℝ) (hw : ∀ x, 0 < w x) : PMF (Fin 7) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x / ∑ y : Fin 7, w y)) <| by
    have hZ : 0 < ∑ y : Fin 7, w y := Finset.sum_pos (fun y _ ↦ hw y) Finset.univ_nonempty
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (hw y).le hZ.le),
      ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

private noncomputable def pathMetropolisChain (w : Fin 7 → ℝ) (hw : ∀ x, 0 < w x) :
    Cslib.Probability.MarkovChain (Fin 7) where
  step x :=
    PMF.ofFintype
      (fun y ↦ ENNReal.ofReal (if y = x then
        1 - ∑ z ∈ Finset.univ.erase x, pathMetropolisOff w x z
      else pathMetropolisOff w x y))
      (pathMetropolisChain_sum_one hw x)

private theorem pathMetropolisChain_apply_ne {w : Fin 7 → ℝ} (hw : ∀ x, 0 < w x)
    {x y : Fin 7} (hxy : x ≠ y) :
    (pathMetropolisChain w hw x y).toReal = pathMetropolisOff w x y := by
  change (PMF.ofFintype _ (pathMetropolisChain_sum_one hw x) y).toReal = _
  rw [PMF.ofFintype_apply, ite_eq_right hxy.symm,
    ENNReal.toReal_ofReal (pathMetropolisOff_nonneg hw x y)]

private theorem pathMetropolisChain_apply_self {w : Fin 7 → ℝ} (hw : ∀ x, 0 < w x) (x : Fin 7) :
    (pathMetropolisChain w hw x x).toReal =
      1 - ∑ z ∈ Finset.univ.erase x, pathMetropolisOff w x z := by
  change (PMF.ofFintype _ (pathMetropolisChain_sum_one hw x) x).toReal = _
  rw [PMF.ofFintype_apply, ite_eq_left rfl,
    ENNReal.toReal_ofReal (by linarith [pathMetropolisOff_sum_le_half hw x])]

private theorem pathMetropolisChain_isReversible {w : Fin 7 → ℝ} (hw : ∀ x, 0 < w x) :
    (pathMetropolisChain w hw).IsReversible (pathMetropolisPMF w hw) := by
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  have hZ : 0 < ∑ z : Fin 7, w z := Finset.sum_pos (fun z _ ↦ hw z) Finset.univ_nonempty
  have hne1 : pathMetropolisPMF w hw x * pathMetropolisChain w hw x y ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hne2 : pathMetropolisPMF w hw y * pathMetropolisChain w hw y x ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    pathMetropolisChain_apply_ne hw hxy, pathMetropolisChain_apply_ne hw hxy.symm]
  congr 1
  have hπ : ∀ z : Fin 7, (pathMetropolisPMF w hw z).toReal = w z / ∑ u : Fin 7, w u := fun z ↦ by
    rw [pathMetropolisPMF, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (hw z).le hZ.le)]
  rw [hπ x, hπ y]
  dsimp only [pathMetropolisOff]
  have hadj : pathAdj x y ↔ pathAdj y x := or_comm
  by_cases h : pathAdj x y
  · rw [ite_eq_left h, ite_eq_left (hadj.mp h)]
    have hmin : w x * min 1 (w y / w x) = min (w x) (w y) := by
      rw [mul_min_of_nonneg _ _ (hw x).le, mul_one, mul_div_cancel₀ _ (hw x).ne']
    have hmin' : w y * min 1 (w x / w y) = min (w y) (w x) := by
      rw [mul_min_of_nonneg _ _ (hw y).le, mul_one, mul_div_cancel₀ _ (hw y).ne']
    calc (w x / ∑ u : Fin 7, w u) * (1 / 4 * min 1 (w y / w x))
        = (1 / 4) / (∑ u : Fin 7, w u) * (w x * min 1 (w y / w x)) := by ring
      _ = (1 / 4) / (∑ u : Fin 7, w u) * min (w x) (w y) := by rw [hmin]
      _ = (1 / 4) / (∑ u : Fin 7, w u) * min (w y) (w x) := by rw [min_comm]
      _ = (1 / 4) / (∑ u : Fin 7, w u) * (w y * min 1 (w x / w y)) := by rw [hmin']
      _ = (w y / ∑ u : Fin 7, w u) * (1 / 4 * min 1 (w x / w y)) := by ring
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hadj.mpr h')), mul_zero, mul_zero]

private theorem pathMetropolis_ne_zero_iff {w : Fin 7 → ℝ} (hw : ∀ x, 0 < w x)
    {x y : Fin 7} (hxy : x ≠ y) :
    pathMetropolisChain w hw x y ≠ 0 ↔ pathAdj x y := by
  have hiff : pathMetropolisChain w hw x y ≠ 0 ↔ 0 < (pathMetropolisChain w hw x y).toReal :=
    ⟨fun h ↦ ENNReal.toReal_pos h (PMF.apply_ne_top _ _),
     fun h h0 ↦ by rw [h0, ENNReal.toReal_zero] at h; exact lt_irrefl 0 h⟩
  rw [hiff, pathMetropolisChain_apply_ne hw hxy]
  dsimp only [pathMetropolisOff]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ mul_pos (by norm_num) (lt_min zero_lt_one (div_pos (hw y) (hw x)))⟩
  · simp [h]

private def fin7Asc (a : ℕ) : (k : ℕ) → a + k < 7 → List (Fin 7)
  | 0, h => [⟨a, by omega⟩]
  | k + 1, h => ⟨a, by omega⟩ :: fin7Asc (a + 1) k (by omega)

private def fin7Desc (a : ℕ) : (k : ℕ) → a < 7 → List (Fin 7)
  | 0, h => [⟨a, h⟩]
  | k + 1, h => ⟨a, h⟩ :: fin7Desc (a - 1) k (by omega)

private theorem fin7Asc_head (a k : ℕ) (h : a + k < 7) :
    (fin7Asc a k h).head? = some ⟨a, by omega⟩ := by cases k <;> rfl

private theorem fin7Desc_head (a k : ℕ) (h : a < 7) :
    (fin7Desc a k h).head? = some ⟨a, h⟩ := by cases k <;> rfl

private theorem fin7Asc_last (a k : ℕ) (h : a + k < 7) :
    (fin7Asc a k h).getLast? = some ⟨a + k, h⟩ := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (⟨a, by omega⟩ :: fin7Asc (a + 1) k (by omega)).getLast? = _
    rw [List.getLast?_cons, ih (a + 1) (by omega), Option.getD_some]
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem fin7Desc_last (a k : ℕ) (h : a < 7) (hka : k ≤ a) :
    (fin7Desc a k h).getLast? = some ⟨a - k, by omega⟩ := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (⟨a, h⟩ :: fin7Desc (a - 1) k (by omega)).getLast? = _
    rw [List.getLast?_cons, ih (a - 1) (by omega) (by omega), Option.getD_some]
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem fin7Asc_mem_ge {a k : ℕ} {h : a + k < 7} {v : Fin 7} (hv : v ∈ fin7Asc a k h) :
    a ≤ v.val := by
  induction k generalizing a with
  | zero =>
    simp only [fin7Asc, List.mem_singleton] at hv
    rw [hv]
  | succ k ih =>
    rcases List.mem_cons.mp hv with rfl | htail
    · exact le_rfl
    · have := ih htail; omega

private theorem fin7Desc_mem_le {a k : ℕ} {h : a < 7} {v : Fin 7} (hka : k ≤ a)
    (hv : v ∈ fin7Desc a k h) : v.val ≤ a := by
  induction k generalizing a with
  | zero =>
    simp only [fin7Desc, List.mem_singleton] at hv
    rw [hv]
  | succ k ih =>
    rcases List.mem_cons.mp hv with rfl | htail
    · exact le_rfl
    · have := ih (by omega) htail; omega

private theorem fin7Asc_nodup (a k : ℕ) (h : a + k < 7) : (fin7Asc a k h).Nodup := by
  induction k generalizing a with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    exact List.nodup_cons.mpr
      ⟨fun hm ↦ by have hge := fin7Asc_mem_ge hm; dsimp at hge; omega, ih (a + 1) (by omega)⟩

private theorem fin7Desc_nodup (a k : ℕ) (h : a < 7) (hka : k ≤ a) : (fin7Desc a k h).Nodup := by
  induction k generalizing a with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    exact List.nodup_cons.mpr
      ⟨fun hm ↦ by have hle := fin7Desc_mem_le (by omega) hm; dsimp at hle; omega,
       ih (a - 1) (by omega) (by omega)⟩

private theorem fin7Asc_edges {a k : ℕ} {h : a + k < 7} {e : Fin 7 × Fin 7}
    (he : e ∈ pathEdges (fin7Asc a k h)) :
    e.1.val + 1 = e.2.val ∧ a ≤ e.1.val ∧ e.2.val ≤ a + k := by
  induction k generalizing a with
  | zero =>
    change e ∈ pathEdges [⟨a, h⟩] at he
    rw [pathEdges_singleton] at he; simp at he
  | succ k ih =>
    cases k with
    | zero =>
      change e ∈ pathEdges [⟨a, by omega⟩, ⟨a + 1, by omega⟩] at he
      rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
      subst he; dsimp; omega
    | succ k' =>
      change e ∈ pathEdges (⟨a, by omega⟩ :: ⟨a + 1, by omega⟩ ::
        fin7Asc (a + 2) k' (by omega)) at he
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | htail
      · dsimp; omega
      · obtain ⟨h1, h2, h3⟩ := ih (a := a + 1) (h := by omega) htail
        exact ⟨h1, by omega, by omega⟩

private theorem fin7Desc_edges {a k : ℕ} {h : a < 7} {e : Fin 7 × Fin 7} (hka : k ≤ a)
    (he : e ∈ pathEdges (fin7Desc a k h)) :
    e.2.val + 1 = e.1.val ∧ a - k ≤ e.2.val ∧ e.1.val ≤ a := by
  induction k generalizing a with
  | zero =>
    change e ∈ pathEdges [⟨a, h⟩] at he
    rw [pathEdges_singleton] at he; simp at he
  | succ k ih =>
    cases k with
    | zero =>
      change e ∈ pathEdges [⟨a, h⟩, ⟨a - 1, by omega⟩] at he
      rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
      subst he; dsimp; omega
    | succ k' =>
      change e ∈ pathEdges (⟨a, h⟩ :: ⟨a - 1, by omega⟩ ::
        fin7Desc (a - 2) k' (by omega)) at he
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | htail
      · dsimp; omega
      · obtain ⟨h1, h2, h3⟩ := ih (a := a - 1) (h := by omega) (by omega) htail
        exact ⟨h1, by omega, by omega⟩

private theorem fin7Asc_len (a k : ℕ) (h : a + k < 7) : pathLen (fin7Asc a k h) = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hstep : pathLen (fin7Asc a (k' + 2) h) =
          pathLen (fin7Asc (a + 1) (k' + 1) (by omega)) + 1 := rfl
      rw [hstep, ih (a + 1) (by omega)]

private theorem fin7Desc_len (a k : ℕ) (h : a < 7) : pathLen (fin7Desc a k h) = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hstep : pathLen (fin7Desc a (k' + 2) h) =
          pathLen (fin7Desc (a - 1) (k' + 1) (by omega)) + 1 := rfl
      rw [hstep, ih (a - 1) (by omega)]

private def fin7Path (x y : Fin 7) : List (Fin 7) :=
  if h : x.val ≤ y.val then
    fin7Asc x.val (y.val - x.val) (by omega)
  else
    fin7Desc x.val (x.val - y.val) x.isLt

private theorem fin7_crosses_23 {l : List (Fin 7)} {a b : Fin 7}
    (hhead : l.head? = some a) (hlast : l.getLast? = some b)
    (ha : a.val ≤ 2) (hb : 3 ≤ b.val)
    (hstep : ∀ e ∈ pathEdges l, e.2.val ≤ e.1.val + 1) :
    ((2 : Fin 7), (3 : Fin 7)) ∈ pathEdges l := by
  induction l generalizing a with
  | nil => simp at hhead
  | cons u t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; omega
    | cons v t' =>
      simp only [List.getLast?_cons_cons] at hlast
      have hfirst : v.val ≤ u.val + 1 :=
        hstep (u, v) (by rw [pathEdges_cons_cons]; exact List.mem_cons_self)
      by_cases hv : v.val ≤ 2
      · exact List.mem_cons_of_mem (u, v)
          (ih rfl hlast hv fun e he ↦ hstep e (List.mem_cons_of_mem (u, v) he))
      · have hu2 : u = 2 := Fin.ext (by omega)
        have hv3 : v = 3 := Fin.ext (by omega)
        subst hu2; subst hv3; exact List.mem_cons_self

private noncomputable def ceWtilde : Fin 7 → ℝ :=
  ![1 / 1000, 1 / 100000, 1 / 100000, 1 / 100000, 1 / 100000, 1 / 100000, 99895 / 100000]

private noncomputable def ceW : Fin 7 → ℝ :=
  ![1 / 1000, 1 / 10 ^ 8, 1 / 10 ^ 11, 1 / 10 ^ 14, 1 / 10 ^ 11, 1 / 10 ^ 8, 99895 / 100000]

private theorem ceWtilde_pos (x : Fin 7) : 0 < ceWtilde x := by
  fin_cases x <;> norm_num [ceWtilde]

private theorem ceW_pos (x : Fin 7) : 0 < ceW x := by
  fin_cases x <;> norm_num [ceW]

private theorem ce_off_ratio_le (u v : Fin 7) :
    pathMetropolisOff ceWtilde u v ≤ 1000 * pathMetropolisOff ceW u v := by
  dsimp only [pathMetropolisOff]
  by_cases hadj : pathAdj u v
  · rw [ite_eq_left hadj, ite_eq_left hadj]
    have hup : ∀ k : Fin 6,
        min 1 (ceWtilde k.succ / ceWtilde k.castSucc) ≤
          1000 * min 1 (ceW k.succ / ceW k.castSucc) := by
      intro k; fin_cases k <;> norm_num [ceW, ceWtilde]
    have hdn : ∀ k : Fin 6,
        min 1 (ceWtilde k.castSucc / ceWtilde k.succ) ≤
          1000 * min 1 (ceW k.castSucc / ceW k.succ) := by
      intro k; fin_cases k <;> norm_num [ceW, ceWtilde]
    rcases hadj with h | h
    · let k : Fin 6 := ⟨u.val, by omega⟩
      have hu : u = k.castSucc := Fin.ext rfl
      have hv : v = k.succ := Fin.ext h.symm
      rw [hu, hv]; linarith [hup k]
    · let k : Fin 6 := ⟨v.val, by omega⟩
      have hv : v = k.castSucc := Fin.ext rfl
      have hu : u = k.succ := Fin.ext h.symm
      rw [hu, hv]; linarith [hdn k]
  · rw [ite_eq_right hadj, ite_eq_right hadj, mul_zero]

private theorem wtilde_cap_eq (u v : Fin 7) (hadj : pathAdj u v) :
    ceWtilde u * pathMetropolisOff ceWtilde u v = 1 / 400000 := by
  dsimp only [pathMetropolisOff]
  rw [ite_eq_left hadj]
  have hmin : ceWtilde u * (1 / 4 * min 1 (ceWtilde v / ceWtilde u)) =
      1 / 4 * min (ceWtilde u) (ceWtilde v) := by
    rw [mul_left_comm, mul_min_of_nonneg _ _ (ceWtilde_pos u).le, mul_one,
      mul_div_cancel₀ _ (ceWtilde_pos u).ne']
  rw [hmin]
  have hmin_val : min (ceWtilde u) (ceWtilde v) = 1 / 100000 := by
    have hle_all : ∀ x : Fin 7, (1 / 100000 : ℝ) ≤ ceWtilde x := by
      intro x; fin_cases x <;> norm_num [ceWtilde]
    have hmid : ∀ x : Fin 7, x ≠ 0 → x ≠ 6 → ceWtilde x = 1 / 100000 := by
      intro x h0 h6; fin_cases x <;> simp_all [ceWtilde]
    by_cases hu : u ≠ 0 ∧ u ≠ 6
    · rw [hmid u hu.1 hu.2, min_eq_left (hle_all v)]
    · have hv : v ≠ 0 ∧ v ≠ 6 := by
        rcases hadj with h | h <;> constructor <;> intro hv <;> subst hv <;> omega
      rw [hmid v hv.1 hv.2, min_eq_right (hle_all u)]
  rw [hmin_val]; norm_num

private theorem fin7Path_edge_side {u v x y : Fin 7} (hm : (u, v) ∈ pathEdges (fin7Path x y)) :
    (u.val + 1 = v.val ∧ x.val ≤ u.val ∧ v.val ≤ y.val) ∨
    (v.val + 1 = u.val ∧ y.val ≤ v.val ∧ u.val ≤ x.val) := by
  dsimp only [fin7Path] at hm
  split_ifs at hm with h
  · obtain ⟨h1, h2, h3⟩ := fin7Asc_edges hm
    dsimp only at h1 h2 h3
    exact Or.inl ⟨h1, h2, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := fin7Desc_edges (by omega) hm
    dsimp only at h1 h2 h3
    exact Or.inr ⟨h1, by omega, h3⟩

private noncomputable def ceGammaTilde :
    CanonicalPathsOn (pathMetropolisChain ceWtilde ceWtilde_pos) Finset.univ where
  path := fin7Path
  head_eq := fun x _ y _ ↦ by
    dsimp only [fin7Path]; split_ifs with h
    · exact fin7Asc_head _ _ _
    · exact fin7Desc_head _ _ _
  last_eq := fun x _ y _ ↦ by
    dsimp only [fin7Path]; split_ifs with h
    · rw [fin7Asc_last]; congr 1; exact Fin.ext (by dsimp; omega)
    · rw [fin7Desc_last _ _ _ (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  mem_sub := fun _ _ _ _ v _ ↦ Finset.mem_univ v
  adj := fun _ _ _ _ e he ↦ by
    rcases fin7Path_edge_side he with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · have hne : e.1 ≠ e.2 := fun heq ↦ by rw [heq] at h1; omega
      exact (pathMetropolis_ne_zero_iff ceWtilde_pos hne).mpr (Or.inl h1)
    · have hne : e.1 ≠ e.2 := fun heq ↦ by rw [heq] at h1; omega
      exact (pathMetropolis_ne_zero_iff ceWtilde_pos hne).mpr (Or.inr h1)
  nodup := fun _ _ _ _ ↦ by
    dsimp only [fin7Path]; split_ifs with h
    · exact fin7Asc_nodup _ _ _
    · exact fin7Desc_nodup _ _ _ (by omega)

private theorem ce_congestion :
    HasPathCongestionOn (pathMetropolisChain ceWtilde ceWtilde_pos)
      (pathMetropolisPMF ceWtilde ceWtilde_pos) Finset.univ ceGammaTilde 2600 := by
  have hZt : ∑ x : Fin 7, ceWtilde x = 1 := by rw [Fin.sum_univ_seven]; norm_num [ceWtilde]
  have hπt_val : ∀ x : Fin 7, (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal = ceWtilde x :=
    fun x ↦ by
      rw [pathMetropolisPMF, PMF.ofFintype_apply, hZt, div_one,
        ENNReal.toReal_ofReal (ceWtilde_pos x).le]
  have hlen_le6 : ∀ x y : Fin 7, pathLen (fin7Path x y) ≤ 6 := fun x y ↦ by
    dsimp only [fin7Path]
    split_ifs with h
    · rw [fin7Asc_len]; omega
    · rw [fin7Desc_len]; omega
  have hsum_0to5 : ∑ x ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)),
      (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal = 105 / 100000 := by
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, hπt_val]
    norm_num [ceWtilde]
  intro u _ v _ huv hPne
  have hadj : pathAdj u v := (pathMetropolis_ne_zero_iff ceWtilde_pos huv).mp hPne
  have hcap : (pathMetropolisPMF ceWtilde ceWtilde_pos u).toReal *
      (pathMetropolisChain ceWtilde ceWtilde_pos u v).toReal = 1 / 400000 := by
    rw [hπt_val u, pathMetropolisChain_apply_ne ceWtilde_pos huv]
    exact wtilde_cap_eq u v hadj
  rw [mul_assoc, hcap]
  have hbox : ∀ A B : Finset (Fin 7),
      (∀ x y : Fin 7, (u, v) ∈ pathEdges (ceGammaTilde.path x y) → x ∈ A ∧ y ∈ B) →
      (∑ x ∈ A, (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal) *
        (∑ y ∈ B, (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal) ≤ 105 / 100000 →
      ∑ x : Fin 7, ∑ y : Fin 7,
        (if (u, v) ∈ pathEdges (ceGammaTilde.path x y) then
          (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal *
            (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal *
            (pathLen (ceGammaTilde.path x y) : ℝ)
        else 0) ≤ 2600 * (1 / 400000) := by
    intro A B hAB hprod
    calc ∑ x : Fin 7, ∑ y : Fin 7,
            (if (u, v) ∈ pathEdges (ceGammaTilde.path x y) then
              (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal *
                (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal *
                (pathLen (ceGammaTilde.path x y) : ℝ)
            else 0)
        ≤ ∑ x : Fin 7, ∑ y : Fin 7,
            if x ∈ A ∧ y ∈ B then
              6 * (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal *
                (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal
            else 0 := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          split_ifs with hm hxy
          · have h6 : (pathLen (ceGammaTilde.path x y) : ℝ) ≤ 6 := by
              exact_mod_cast hlen_le6 x y
            have hnn : 0 ≤ (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal *
                (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal :=
              mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            nlinarith
          · exact absurd (hAB x y hm) hxy
          · positivity
          · exact le_rfl
      _ = 6 * ((∑ x ∈ A, (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal) *
            (∑ y ∈ B, (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal)) := by
          have hrew : ∀ x : Fin 7,
              ∑ y : Fin 7,
                (if x ∈ A ∧ y ∈ B then
                  6 * (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal *
                    (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal
                else 0) =
              if x ∈ A then
                6 * (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal *
                  ∑ y ∈ B, (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal
              else 0 := by
            intro x
            by_cases hx : x ∈ A
            · rw [ite_eq_left hx, Finset.mul_sum]
              have hinner :
                  ∑ y : Fin 7,
                    (if x ∈ A ∧ y ∈ B then
                      6 * (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal *
                        (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal
                    else 0) =
                  ∑ y : Fin 7,
                    (if y ∈ B then
                      6 * (pathMetropolisPMF ceWtilde ceWtilde_pos x).toReal *
                        (pathMetropolisPMF ceWtilde ceWtilde_pos y).toReal
                    else 0) :=
                Finset.sum_congr rfl fun y _ ↦ by simp [hx]
              rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            · rw [ite_eq_right hx]
              exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
          simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      _ ≤ 2600 * (1 / 400000) := by linarith
  rcases hadj with huv1 | hvu1
  · refine hbox ({0, 1, 2, 3, 4, 5}) Finset.univ (fun x y hm ↦ ?_) ?_
    · rcases fin7Path_edge_side hm with ⟨_, hxu, _⟩ | ⟨hvu, _, _⟩
      · refine ⟨?_, Finset.mem_univ y⟩
        have : x.val < 6 := by omega
        fin_cases x <;> simp_all
      · omega
    · rw [hsum_0to5, Cslib.Probability.PMF.sum_toReal _, mul_one]
  · refine hbox Finset.univ ({0, 1, 2, 3, 4, 5}) (fun x y hm ↦ ?_) ?_
    · rcases fin7Path_edge_side hm with ⟨huv', _, _⟩ | ⟨_, hyv, _⟩
      · omega
      · refine ⟨Finset.mem_univ x, ?_⟩
        have : y.val < 6 := by omega
        fin_cases y <;> simp_all
    · rw [hsum_0to5, Cslib.Probability.PMF.sum_toReal _, one_mul]

/-- **Counterexample to the literal copying typo in Theorem 3.1 (`\label{mostpaths}`,
`main.tex:243`)**:
In `main.tex:243`, the bound `π(Ω_G) ≥ 1 - 3 a² ρ̃ θ π(Ω_θ)` is written in place of Crosson–Harrow's
`1 - 3 a² ρ̃ π̃(Ω_θ)`. On the 7-state path graph `0 - 1 - 2 - 3 - 4 - 5 - 6` with lazy reversible
Metropolis chains `(P, π)` and `(P̃, π̃)` sharing the exact same edge set, exact maximum ratio
`a = max_x π(x)/π̃(x)`, `θ = 1/500`, `ρ̃ = 2600`, and `3 a² ρ̃ π̃(Ω_θ) < 1`, EVERY subset
`G ⊆ Fin 7` satisfying the literal inequality `π(G) ≥ 1 - 3 a² ρ̃ θ π(Ω_θ)` and EVERY canonical
path system `Γ_G` on `G` for `P` has congestion strictly exceeding the claimed bound
`16 · R · a² · ρ̃ · θ⁻¹` (where `∀ u v, P̃(u, v) ≤ R P(u, v)` with `R = 1000`). -/
theorem most_paths_literal_typo_counterexample :
    ∃ (P Ptilde : Cslib.Probability.MarkovChain (Fin 7)) (π πtilde : PMF (Fin 7))
      (a : ℝ) (Γtilde : CanonicalPathsOn Ptilde Finset.univ),
      P.IsReversible π ∧
      Ptilde.IsReversible πtilde ∧
      (∀ x : Fin 7, (2 : ℝ≥0∞)⁻¹ ≤ P x x) ∧
      (∀ x : Fin 7, (2 : ℝ≥0∞)⁻¹ ≤ Ptilde x x) ∧
      (∀ u v : Fin 7, u ≠ v → (P u v ≠ 0 ↔ Ptilde u v ≠ 0)) ∧
      (∀ x : Fin 7, (π x).toReal ≤ a * (πtilde x).toReal) ∧
      (∃ x : Fin 7, (π x).toReal = a * (πtilde x).toReal) ∧
      (∀ u v : Fin 7, (Ptilde u v).toReal ≤ 1000 * (P u v).toReal) ∧
      HasPathCongestionOn Ptilde πtilde Finset.univ Γtilde 2600 ∧
      3 * a ^ 2 * 2600 * (∑ x ∈ omegaThetaSet π πtilde (1 / 500), (πtilde x).toReal) < 1 ∧
      ∀ (G : Finset (Fin 7)) (ΓG : CanonicalPathsOn P G) (ρ : ℝ),
        1 - 3 * a ^ 2 * 2600 * (1 / 500 : ℝ) *
            (∑ x ∈ omegaThetaSet π πtilde (1 / 500), (π x).toReal) ≤
          ∑ x ∈ G, (π x).toReal →
        HasPathCongestionOn P π G ΓG ρ →
        16 * 1000 * a ^ 2 * 2600 * (1 / 500 : ℝ)⁻¹ < ρ := by
  have hZt : ∑ x : Fin 7, ceWtilde x = 1 := by rw [Fin.sum_univ_seven]; norm_num [ceWtilde]
  set Z : ℝ := ∑ x : Fin 7, ceW x
  have hZ_val : Z = 99995 / 100000 + 2 / 10 ^ 8 + 2 / 10 ^ 11 + 1 / 10 ^ 14 := by
    dsimp only [Z]; rw [Fin.sum_univ_seven]; norm_num [ceW]
  have hZ_pos : 0 < Z := by linarith only [hZ_val]
  have hZ_lo : 99995 / 100000 < Z := by linarith only [hZ_val]
  have hZ_lt1 : Z < 1 := by linarith only [hZ_val]
  let πtilde := pathMetropolisPMF ceWtilde ceWtilde_pos
  let π := pathMetropolisPMF ceW ceW_pos
  let Ptilde := pathMetropolisChain ceWtilde ceWtilde_pos
  let P := pathMetropolisChain ceW ceW_pos
  have hπt_val : ∀ x : Fin 7, (πtilde x).toReal = ceWtilde x := fun x ↦ by
    dsimp only [πtilde]; rw [pathMetropolisPMF, PMF.ofFintype_apply, hZt, div_one,
      ENNReal.toReal_ofReal (ceWtilde_pos x).le]
  have hπ_val : ∀ x : Fin 7, (π x).toReal = ceW x / Z := fun x ↦ by
    dsimp only [π]; rw [pathMetropolisPMF, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (ceW_pos x).le hZ_pos.le)]
  set a : ℝ := Z⁻¹
  have ha_ge1 : 1 < a := by rw [one_lt_inv₀ hZ_pos]; exact hZ_lt1
  have ha_le : a < 10001 / 10000 := by rw [inv_lt_comm₀ hZ_pos (by norm_num)]; linarith only [hZ_lo]
  have hhalf_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hlazy_P : ∀ x : Fin 7, (2 : ℝ≥0∞)⁻¹ ≤ P x x := fun x ↦ by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (P x) x), hhalf_eq]
    exact ENNReal.ofReal_le_ofReal (by
      rw [pathMetropolisChain_apply_self ceW_pos x]
      linarith [pathMetropolisOff_sum_le_half ceW_pos x])
  have hlazy_Pt : ∀ x : Fin 7, (2 : ℝ≥0∞)⁻¹ ≤ Ptilde x x := fun x ↦ by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (Ptilde x) x), hhalf_eq]
    exact ENNReal.ofReal_le_ofReal (by
      rw [pathMetropolisChain_apply_self ceWtilde_pos x]
      linarith [pathMetropolisOff_sum_le_half ceWtilde_pos x])
  have hsame : ∀ u v : Fin 7, u ≠ v → (P u v ≠ 0 ↔ Ptilde u v ≠ 0) := fun u v huv ↦ by
    rw [pathMetropolis_ne_zero_iff ceW_pos huv, pathMetropolis_ne_zero_iff ceWtilde_pos huv]
  have ha_bound : ∀ x : Fin 7, (π x).toReal ≤ a * (πtilde x).toReal := fun x ↦ by
    rw [hπ_val x, hπt_val x, div_eq_inv_mul]
    have hle : ceW x ≤ ceWtilde x := by fin_cases x <;> norm_num [ceW, ceWtilde]
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hZ_pos.le)
  have ha_eq : (π 0).toReal = a * (πtilde 0).toReal := by
    rw [hπ_val 0, hπt_val 0, div_eq_inv_mul]; rfl
  have hR_bound : ∀ u v : Fin 7, (Ptilde u v).toReal ≤ 1000 * (P u v).toReal := by
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · have h1 : (Ptilde u u).toReal ≤ 1 := by
        rw [pathMetropolisChain_apply_self ceWtilde_pos u]
        have hnn : 0 ≤ ∑ z ∈ Finset.univ.erase u, pathMetropolisOff ceWtilde u z :=
          Finset.sum_nonneg fun z _ ↦ pathMetropolisOff_nonneg ceWtilde_pos u z
        linarith
      have h2 : (1 / 2 : ℝ) ≤ (P u u).toReal := by
        rw [pathMetropolisChain_apply_self ceW_pos u]
        linarith [pathMetropolisOff_sum_le_half ceW_pos u]
      linarith
    · rw [pathMetropolisChain_apply_ne ceWtilde_pos huv, pathMetropolisChain_apply_ne ceW_pos huv]
      exact ce_off_ratio_le u v
  have hΩθ : omegaThetaSet π πtilde (1 / 500) = {1, 2, 3, 4, 5} := by
    have hset : ∀ x : Fin 7, x ∈ ({1, 2, 3, 4, 5} : Finset (Fin 7)) ↔ x ≠ 0 ∧ x ≠ 6 := by decide
    ext x
    rw [mem_omegaThetaSet, hπ_val x, hπt_val x, hset x, div_le_iff₀ hZ_pos]
    constructor
    · intro hle
      constructor <;> (rintro rfl; norm_num [ceW, ceWtilde] at hle; linarith only [hle, hZ_lt1])
    · rintro ⟨h0, h6⟩
      fin_cases x
      · exact absurd rfl h0
      · norm_num [ceW, ceWtilde]; linarith only [hZ_lo]
      · norm_num [ceW, ceWtilde]; linarith only [hZ_lo]
      · norm_num [ceW, ceWtilde]; linarith only [hZ_lo]
      · norm_num [ceW, ceWtilde]; linarith only [hZ_lo]
      · norm_num [ceW, ceWtilde]; linarith only [hZ_lo]
      · exact absurd rfl h6
  have hsum_15 : ∀ f : Fin 7 → ℝ,
      ∑ x ∈ ({1, 2, 3, 4, 5} : Finset (Fin 7)), f x = f 1 + f 2 + f 3 + f 4 + f 5 := fun f ↦ by
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    ring
  have hπt_Ωθ : ∑ x ∈ omegaThetaSet π πtilde (1 / 500), (πtilde x).toReal = 5 / 100000 := by
    rw [hΩθ, hsum_15, hπt_val, hπt_val, hπt_val, hπt_val, hπt_val]
    norm_num [ceWtilde]
  have hπ_Ωθ : ∑ x ∈ omegaThetaSet π πtilde (1 / 500), (π x).toReal < 3 / 10 ^ 8 := by
    rw [hΩθ, hsum_15, hπ_val, hπ_val, hπ_val, hπ_val, hπ_val]
    have hnum : (ceW 1 + ceW 2 + ceW 3 + ceW 4 + ceW 5) / Z < 3 / 10 ^ 8 := by
      rw [div_lt_iff₀ hZ_pos]; norm_num [ceW]; linarith only [hZ_lo]
    have hadd : ceW 1 / Z + ceW 2 / Z + ceW 3 / Z + ceW 4 / Z + ceW 5 / Z =
        (ceW 1 + ceW 2 + ceW 3 + ceW 4 + ceW 5) / Z := by ring
    linarith only [hnum, hadd]
  have ha2_lt : a ^ 2 < 2 := by nlinarith only [ha_ge1, ha_le]
  have hhyp : 3 * a ^ 2 * 2600 * (∑ x ∈ omegaThetaSet π πtilde (1 / 500), (πtilde x).toReal) < 1 :=
    by rw [hπt_Ωθ]; linarith only [ha2_lt]
  refine ⟨P, Ptilde, π, πtilde, a, ceGammaTilde, pathMetropolisChain_isReversible ceW_pos,
    pathMetropolisChain_isReversible ceWtilde_pos, hlazy_P, hlazy_Pt, hsame, ha_bound, ⟨0, ha_eq⟩,
    hR_bound, ce_congestion, hhyp, ?_⟩
  intro G ΓG ρ hG_lit hcongG
  have hloss_lt :
      3 * a ^ 2 * 2600 * (1 / 500 : ℝ) *
        (∑ x ∈ omegaThetaSet π πtilde (1 / 500), (π x).toReal) < 1 / 1000 := by
    have hnn : 0 ≤ ∑ x ∈ omegaThetaSet π πtilde (1 / 500), (π x).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    nlinarith only [ha2_lt, hπ_Ωθ, hnn]
  have h0_mem : (0 : Fin 7) ∈ G := by
    by_contra h0
    have hsub : G ⊆ Finset.univ.erase (0 : Fin 7) := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ h0 (h ▸ hx), Finset.mem_univ x⟩
    have hle : ∑ x ∈ G, (π x).toReal ≤ 1 - (π 0).toReal := by
      have h1 := Cslib.Probability.PMF.sum_toReal π
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))] at h1
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ (π x).toReal) hsub
        fun _ _ _ ↦ ENNReal.toReal_nonneg
      linarith only [h1, h2]
    have hπ0 : 1 / 1000 < (π 0).toReal := by
      rw [hπ_val 0, lt_div_iff₀ hZ_pos]; norm_num [ceW]; linarith only [hZ_lt1]
    linarith only [hG_lit, hloss_lt, hle, hπ0]
  have h6_mem : (6 : Fin 7) ∈ G := by
    by_contra h6
    have hsub : G ⊆ Finset.univ.erase (6 : Fin 7) := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ h6 (h ▸ hx), Finset.mem_univ x⟩
    have hle : ∑ x ∈ G, (π x).toReal ≤ 1 - (π 6).toReal := by
      have h1 := Cslib.Probability.PMF.sum_toReal π
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (6 : Fin 7))] at h1
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ (π x).toReal) hsub
        fun _ _ _ ↦ ENNReal.toReal_nonneg
      linarith only [h1, h2]
    have hπ6 : 1 / 1000 < (π 6).toReal := by
      rw [hπ_val 6, lt_div_iff₀ hZ_pos]; norm_num [ceW]; linarith only [hZ_lt1]
    linarith only [hG_lit, hloss_lt, hle, hπ6]
  have h23_in : ((2 : Fin 7), (3 : Fin 7)) ∈ pathEdges (ΓG.path 0 6) := by
    refine fin7_crosses_23 (ΓG.head_eq 0 h0_mem 6 h6_mem) (ΓG.last_eq 0 h0_mem 6 h6_mem)
      (by decide) (by decide) fun e he ↦ ?_
    have hne : e.1 ≠ e.2 := pathEdges_ne_of_nodup (ΓG.nodup 0 h0_mem 6 h6_mem) he
    have hadj := (pathMetropolis_ne_zero_iff ceW_pos hne).mp (ΓG.adj 0 h0_mem 6 h6_mem e he)
    rcases hadj with h | h <;> omega
  have h2_mem : (2 : Fin 7) ∈ G :=
    ΓG.mem_sub 0 h0_mem 6 h6_mem 2 (pathEdges_mem_left_right h23_in).1
  have h3_mem : (3 : Fin 7) ∈ G :=
    ΓG.mem_sub 0 h0_mem 6 h6_mem 3 (pathEdges_mem_left_right h23_in).2
  have hP23_ne : P 2 3 ≠ 0 := (pathMetropolis_ne_zero_iff ceW_pos (by decide)).mpr (by decide)
  have hcong23 := hcongG 2 h2_mem 3 h3_mem (by decide) hP23_ne
  have hlen1 : (1 : ℝ) ≤ (pathLen (ΓG.path 0 6) : ℝ) := by
    have : 1 ≤ (pathEdges (ΓG.path 0 6)).length := List.length_pos_of_mem h23_in
    exact_mod_cast this
  have hterm06 :
      (π 0).toReal * (π 6).toReal ≤
        ∑ x ∈ G, ∑ y ∈ G,
          if ((2 : Fin 7), (3 : Fin 7)) ∈ pathEdges (ΓG.path x y) then
            (π x).toReal * (π y).toReal * (pathLen (ΓG.path x y) : ℝ)
          else 0 := by
    have h1 : (π 0).toReal * (π 6).toReal ≤
        if ((2 : Fin 7), (3 : Fin 7)) ∈ pathEdges (ΓG.path 0 6) then
          (π 0).toReal * (π 6).toReal * (pathLen (ΓG.path 0 6) : ℝ)
        else 0 := by
      rw [ite_eq_left h23_in]
      have hnn : 0 ≤ (π 0).toReal * (π 6).toReal :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      nlinarith only [hlen1, hnn]
    have h2 :
        (if ((2 : Fin 7), (3 : Fin 7)) ∈ pathEdges (ΓG.path 0 6) then
          (π 0).toReal * (π 6).toReal * (pathLen (ΓG.path 0 6) : ℝ)
        else 0) ≤
        ∑ y ∈ G, if ((2 : Fin 7), (3 : Fin 7)) ∈ pathEdges (ΓG.path 0 y) then
          (π 0).toReal * (π y).toReal * (pathLen (ΓG.path 0 y) : ℝ)
        else 0 :=
      Finset.single_le_sum (f := fun y ↦
        if ((2 : Fin 7), (3 : Fin 7)) ∈ pathEdges (ΓG.path 0 y) then
          (π 0).toReal * (π y).toReal * (pathLen (ΓG.path 0 y) : ℝ)
        else 0) (fun _ _ ↦ by split_ifs <;> positivity) h6_mem
    exact (h1.trans h2).trans (Finset.single_le_sum (f := fun x ↦ ∑ y ∈ G,
      if ((2 : Fin 7), (3 : Fin 7)) ∈ pathEdges (ΓG.path x y) then
        (π x).toReal * (π y).toReal * (pathLen (ΓG.path x y) : ℝ)
      else 0) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) h0_mem)
  have hcap23 : (π 2).toReal * (P 2 3).toReal = (1 / 4) * (1 / 10 ^ 14) / Z := by
    rw [hπ_val 2, pathMetropolisChain_apply_ne ceW_pos (by decide)]
    norm_num [pathMetropolisOff, pathAdj, ceW]; ring
  have hprod06 : (1 / 1000 : ℝ) * (99895 / 100000) / Z ^ 2 = (π 0).toReal * (π 6).toReal := by
    rw [hπ_val 0, hπ_val 6]; norm_num [ceW]; ring
  have hρ_lb : (1 / 1000 : ℝ) * (99895 / 100000) / Z ^ 2 ≤ ρ * ((1 / 4) * (1 / 10 ^ 14) / Z) := by
    rw [hprod06, ← hcap23, ← mul_assoc]
    exact hterm06.trans hcong23
  have hρ_gt : (3 * 10 ^ 11 : ℝ) < ρ := by
    have hmul : (1 / 1000 : ℝ) * (99895 / 100000) / Z ≤ ρ * ((1 / 4) * (1 / 10 ^ 14)) := by
      have h1 := mul_le_mul_of_nonneg_right hρ_lb hZ_pos.le
      have h2 : (1 / 1000 : ℝ) * (99895 / 100000) / Z ^ 2 * Z =
          (1 / 1000 : ℝ) * (99895 / 100000) / Z := by field_simp [hZ_pos.ne']
      have h3 : ρ * ((1 / 4) * (1 / 10 ^ 14) / Z) * Z = ρ * ((1 / 4) * (1 / 10 ^ 14)) := by
        field_simp [hZ_pos.ne']
      rwa [h2, h3] at h1
    have hdiv_ge : (99895 / 10 ^ 8 : ℝ) < (1 / 1000 : ℝ) * (99895 / 100000) / Z := by
      rw [lt_div_iff₀ hZ_pos]; linarith only [hZ_lt1]
    linarith only [hmul, hdiv_ge]
  have hclaimed_lt : 16 * 1000 * a ^ 2 * 2600 * (1 / 500 : ℝ)⁻¹ < 5 * 10 ^ 10 := by
    have hinv : (1 / 500 : ℝ)⁻¹ = 500 := by norm_num
    rw [hinv]; linarith only [ha2_lt]
  linarith only [hρ_gt, hclaimed_lt]

end Papers.arxiv_2011_15094
