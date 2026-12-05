module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Richard Yim, Rohith
   Kodukula, Joshua Vendrow, Cherlin Zhu, Hanbaek Lyu, "Learning to predict synchronization of
   coupled oscillators on randomly generated graphs", arXiv:2012.14048 (arXiv:2012.14048v1),
   https://arxiv.org/abs/2012.14048. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.CoupledOscillator.Firefly
public import PaperLib.Dynamics.Flow.CoupledOscillator.Kuramoto
public import PaperLib.Dynamics.Flow.CoupledOscillator.PhaseConfig
public import Papers.arxiv_2012_14048.GreenbergHastingsExtinction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Subgraph Concentration Non-Sufficiency (Question Q3) and Color Displacement Encodings

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
partial-observation subgraph non-sufficiency phenomena for Question Q3 and the GraphLRCN color
displacement matrix encoding $\Delta(X)$ (Supplementary Information eq. (5)) in Bassi, Yim,
Kodukula, Vendrow, Zhu, and Lyu, *Learning to predict synchronization of coupled oscillators on
randomly generated graphs* (`arXiv:2012.14048v1`):

1. **Local Subgraph Concentration vs. Global Synchronization — Question Q3 (`arxiv.tex`,
   lines 455, 518, 532)**:
   - `kuramoto_q3_local_conc_not_global_sync_600`: on `cycleGraph 600`, `kuramotoTwistedCycle 600`
     is strictly open half-circle concentrated on any contiguous block of up to 240 vertices
     (including 30-node and eight 30-node connected subgraphs) at all times, yet never synchronizes.
   - `twinBlowupGraph` quotient-preservation lemmas (`fcaTrajectory_twinBlowup`,
     `ghmTrajectory_twinBlowup`) yielding connected 600-node graphs with 30-node (and eight
     disjoint 30-node) connected subgraphs that stay identically synchronized forever while the
     global 5-color FCA (`fca_q3_local_sync_not_global_sync_600`) and 5-color GHM
     (`ghm_q3_local_sync_not_global_sync_600`) trajectories never synchronize.
2. **GraphLRCN Color Displacement Encoding $\Delta(X)$ (`arxiv.tex`, SI eq. (5), lines 814–818)**:
   - Exact nonzero-entry, connected-graph synchronization, vertex-relabeling (bandwidth reordering),
     and centered-coloring invariance theorems for discrete (`colorDisplacement_properties`,
     `colorDisplacement_fcaCentered_eq`, `colorDisplacement_relabeling_eq_zero_iff`) and
     $2\pi$-periodic (`circleDisplacement_properties`) phase configurations.
-/

public section

namespace Papers.arxiv_2012_14048

open PaperLib.Dynamics SimpleGraph

/-! ### Section 1: Local Subgraph Concentration Does Not Imply Global Synchronization (Q3) -/

section SubgraphNonSufficiency

/-- Question Q3 non-sufficiency for Kuramoto on 600-node rings: `kuramotoTwistedCycle 600` on the
connected graph `cycleGraph 600` is stationary and never synchronizes (both continuous ODE and
forward-Euler), yet its restriction to any contiguous prefix of $m \le 240$ vertices (covering
single 30-node subgraphs and up to eight 30-node subgraphs) is connected and strictly open
half-circle concentrated at all times. -/
theorem kuramoto_q3_local_conc_not_global_sync_600 (K h : ℝ) {m : ℕ} (hm1 : 1 ≤ m)
    (hm240 : m ≤ 240) :
    let X₀ : Fin 600 → AddCircle (2 * Real.pi) :=
      fun j ↦ (kuramotoTwistedCycle 600 j : AddCircle (2 * Real.pi))
    let H : (cycleGraph 600).Subgraph :=
      (⊤ : (cycleGraph 600).Subgraph).induce {j : Fin 600 | j.val < m}
    (cycleGraph 600).Connected ∧
    H.coe.Connected ∧
    (∀ t : ℝ, IsHalfCircleConcentrated (2 * Real.pi)
      (subgraphPhase H (kuramotoFlowCircle (cycleGraph 600) K 0 t X₀))) ∧
    (∀ k : ℕ, IsHalfCircleConcentrated (2 * Real.pi)
      (subgraphPhase H (kuramotoEulerTrajectoryCircle (cycleGraph 600) K h X₀ k))) ∧
    ¬ IsSynchronized X₀ ∧
    ¬ IsEventuallySynchronized (kuramotoEulerTrajectoryCircle (cycleGraph 600) K h X₀) := by
  intro X₀ H
  have hflow : ∀ t : ℝ, kuramotoFlowCircle (cycleGraph 600) K 0 t X₀ = X₀ := fun t ↦ by
    ext j; rw [kuramotoFlowCircle_coe, kuramotoFlow_kuramotoTwistedCycle (by omega) K t]
  have heuler : ∀ k : ℕ, kuramotoEulerTrajectoryCircle (cycleGraph 600) K h X₀ k = X₀ := fun k ↦ by
    ext j; rw [kuramotoEulerTrajectoryCircle_coe,
      kuramotoEulerTrajectory_kuramotoTwistedCycle (by omega) K h k]
  have hHconn : H.coe.Connected := by
    have : Nonempty H.verts := ⟨⟨⟨0, by omega⟩, by simp [H]; omega⟩⟩
    have hreach0 : ∀ v : H.verts, H.coe.Reachable ⟨⟨0, by omega⟩, by simp [H]; omega⟩ v := by
      rintro ⟨⟨j, hj600⟩, hj⟩
      have hjm : j < m := by simpa [H] using hj
      induction j with
      | zero => exact .refl _
      | succ j ih =>
        have hstep : H.coe.Adj ⟨⟨j, by omega⟩, by simp [H]; omega⟩
            ⟨⟨j + 1, hj600⟩, by simp [H]; omega⟩ := by
          rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.induce_adj]
          refine ⟨by simp; omega, by simp; omega, SimpleGraph.Subgraph.top_adj.mpr ?_⟩
          rw [cycleGraph_adj']; right
          rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by simp : j ≤ j + 1))]; simp
        exact (ih (by omega) (by simp [H]; omega) (by omega)).trans hstep.reachable
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  have hhc : IsHalfCircleConcentrated (2 * Real.pi) (subgraphPhase H X₀) := by
    rw [isHalfCircleConcentrated_def]
    refine ⟨0, 2 * Real.pi * ((m - 1 : ℕ) : ℝ) / 600, ?_, ?_, fun v ↦ ?_⟩
    · rw [sub_zero]; positivity
    · have hpi : 0 < Real.pi := Real.pi_pos
      have hm_le : ((m - 1 : ℕ) : ℝ) ≤ 239 := by exact_mod_cast (by omega : m - 1 ≤ 239)
      nlinarith
    · refine ⟨kuramotoTwistedCycle 600 v.1, ⟨by rw [kuramotoTwistedCycle_apply]; positivity, ?_⟩,
        by rw [subgraphPhase_apply]⟩
      rw [kuramotoTwistedCycle_apply]
      have hv_lt : v.1.val < m := by simpa [H] using v.2
      have hv_le : (v.1.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : v.1.val ≤ m - 1)
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
  have hnsync : ¬ IsSynchronized X₀ := not_isSynchronized_kuramotoTwistedCycle_circle (by omega)
  exact ⟨connected_cycleGraph_add_one, hHconn,
    fun t ↦ by rw [hflow t]; exact hhc,
    fun k ↦ by rw [heuler k]; exact hhc,
    hnsync, fun ⟨S, hS⟩ ↦ hnsync (heuler S ▸ hS S le_rfl)⟩

/-- Twin blowup graph along a projection $\pi : V \to W$: vertices $u, v$ are adjacent iff
$G_0.\mathrm{Adj}\,(\pi u)\,(\pi v)$ or they are distinct twins in the same fiber
($\pi u = \pi v$). -/
def twinBlowupGraph {V W : Type*} (G₀ : SimpleGraph W) (π : V → W) : SimpleGraph V where
  Adj u v := G₀.Adj (π u) (π v) ∨ (π u = π v ∧ u ≠ v)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun u h ↦ h.elim (fun h1 ↦ G₀.loopless.irrefl (π u) h1) fun ⟨_, h2⟩ ↦ h2 rfl⟩

/-- Adjacency characterization for `twinBlowupGraph`. -/
theorem twinBlowupGraph_adj {V W : Type*} (G₀ : SimpleGraph W) (π : V → W) (u v : V) :
    (twinBlowupGraph G₀ π).Adj u v ↔ G₀.Adj (π u) (π v) ∨ (π u = π v ∧ u ≠ v) := by rfl

/-- If $G_0$ is connected and $\pi : V \to W$ is surjective, then `twinBlowupGraph G₀ π` is
connected. -/
theorem twinBlowupGraph_connected {V W : Type*} {G₀ : SimpleGraph W} (hG₀ : G₀.Connected)
    {π : V → W} (hπ : Function.Surjective π) : (twinBlowupGraph G₀ π).Connected := by
  have hpre : (twinBlowupGraph G₀ π).Preconnected := fun u v ↦ by
    obtain ⟨w⟩ := hG₀.preconnected (π u) (π v)
    suffices ∀ {a b : W} (p : G₀.Walk a b) (u' v' : V), π u' = a → π v' = b →
        (twinBlowupGraph G₀ π).Reachable u' v' from this w u v rfl rfl
    intro a b p; induction p with
    | nil =>
      intro u' v' hu hv
      by_cases h : u' = v'
      · exact h ▸ .refl _
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨hu.trans hv.symm, h⟩)
    | cons hadj p' ih =>
      rename_i x y z
      intro u' v' hu hv
      obtain ⟨y', hy'⟩ := hπ y
      have hstep : (twinBlowupGraph G₀ π).Adj u' y' := Or.inl (by rw [hu, hy']; exact hadj)
      exact hstep.reachable.trans (ih y' v' hy' hv)
  obtain ⟨w₀⟩ := hG₀.nonempty
  obtain ⟨v₀, _⟩ := hπ w₀
  have : Nonempty V := ⟨v₀⟩
  exact ⟨hpre⟩

/-- Fiber-constant configurations on `twinBlowupGraph G₀ π` evolve identically to the quotient
graph $G_0$ under $\kappa$-color FCA ($\kappa \ge 1$). -/
theorem fcaTrajectory_twinBlowup {V W : Type*} {G₀ : SimpleGraph W} {π : V → W}
    (hπ : Function.Surjective π) (κ : ℕ) (Y₀ : W → ZMod κ) (t : ℕ) :
    fcaTrajectory (twinBlowupGraph G₀ π) κ (Y₀ ∘ π) t = fcaTrajectory G₀ κ Y₀ t ∘ π := by
  have hstep : ∀ Y : W → ZMod κ,
      fcaStep (twinBlowupGraph G₀ π) κ (Y ∘ π) = fcaStep G₀ κ Y ∘ π := fun Y ↦ by
    ext v; simp only [Function.comp_apply]
    have hinh : fcaIsInhibited (twinBlowupGraph G₀ π) κ (Y ∘ π) v ↔
        fcaIsInhibited G₀ κ Y (π v) := by
      rw [fcaIsInhibited_def, fcaIsInhibited_def]; simp only [Function.comp_apply]
      refine and_congr_right fun hgt ↦ ⟨?_, ?_⟩
      · rintro ⟨u, hadj | ⟨heq, _⟩, hu⟩
        · exact ⟨π u, hadj, hu⟩
        · rw [heq, hu, val_natCast_fcaBlinkColor κ] at hgt; omega
      · rintro ⟨w, hadj, hw⟩
        obtain ⟨u, rfl⟩ := hπ w
        exact ⟨u, Or.inl hadj, hw⟩
    by_cases h : fcaIsInhibited G₀ κ Y (π v)
    · rw [fcaStep_of_inhibited (hinh.mpr h), fcaStep_of_inhibited h]; rfl
    · rw [fcaStep_of_not_inhibited (mt hinh.mp h), fcaStep_of_not_inhibited h]; rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [fcaTrajectory_succ, fcaTrajectory_succ, ih, hstep]

/-- Fiber-constant configurations on `twinBlowupGraph G₀ π` evolve identically to the quotient
graph $G_0$ under $\kappa$-color GHM ($\kappa \ge 2$). -/
theorem ghmTrajectory_twinBlowup {V W : Type*} {G₀ : SimpleGraph W} {π : V → W}
    (hπ : Function.Surjective π) {κ : ℕ} (hκ : 2 ≤ κ) (Y₀ : W → ZMod κ) (t : ℕ) :
    ghmTrajectory (twinBlowupGraph G₀ π) κ (Y₀ ∘ π) t = ghmTrajectory G₀ κ Y₀ t ∘ π := by
  have hstep : ∀ Y : W → ZMod κ,
      ghmStep (twinBlowupGraph G₀ π) κ (Y ∘ π) = ghmStep G₀ κ Y ∘ π := fun Y ↦ by
    ext v; simp only [Function.comp_apply]
    by_cases hv : Y (π v) = 0
    · have hv' : (Y ∘ π) v = 0 := hv
      have hexc : (∃ u : V, (twinBlowupGraph G₀ π).Adj v u ∧ (Y ∘ π) u = 1) ↔
          (∃ w : W, G₀.Adj (π v) w ∧ Y w = 1) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨u, hadj | ⟨heq, _⟩, hu⟩
          · exact ⟨π u, hadj, hu⟩
          · change Y (π u) = 1 at hu
            rw [← heq, hv] at hu
            have : Fact (1 < κ) := ⟨by omega⟩
            exact absurd hu zero_ne_one
        · rintro ⟨w, hadj, hw⟩
          obtain ⟨u, rfl⟩ := hπ w
          exact ⟨u, Or.inl hadj, hw⟩
      by_cases h : ∃ w : W, G₀.Adj (π v) w ∧ Y w = 1
      · rw [ghmStep_of_zero_excited hv' (hexc.mpr h), ghmStep_of_zero_excited hv h]
      · rw [ghmStep_of_zero_not_excited hv' fun u hadj hu ↦ h (hexc.mp ⟨u, hadj, hu⟩),
          ghmStep_of_zero_not_excited hv fun w hadj hw ↦ h ⟨w, hadj, hw⟩]
    · have hv' : (Y ∘ π) v ≠ 0 := hv
      rw [ghmStep_of_ne_zero hv', ghmStep_of_ne_zero hv]; rfl
  induction t with
  | zero => simp
  | succ t ih => rw [ghmTrajectory_succ, ghmTrajectory_succ, ih, hstep]

/-- Question Q3 non-sufficiency for 5-color FCA on 600-node graphs: there exists a connected
600-node graph $G$, an initial 5-coloring $X_0$, and a connected induced subgraph $H$ covering
any $m$ vertices ($1 \le m \le 595$, e.g. 30-node or eight 30-node subgraphs) such that $X_t|_H$
is synchronized and discrete half-circle concentrated at every time $t$, yet the global FCA
trajectory is 6-periodic and never synchronizes. -/
theorem fca_q3_local_sync_not_global_sync_600 {m : ℕ} (hm1 : 1 ≤ m) (hm595 : m ≤ 595) :
    ∃ (G : SimpleGraph (Fin 600)) (X₀ : Fin 600 → ZMod 5) (H : G.Subgraph),
      G.Connected ∧
      H.coe.Connected ∧
      (H.verts.ncard = m) ∧
      (∀ t : ℕ, IsSynchronized (subgraphPhase H (fcaTrajectory G 5 X₀ t))) ∧
      (∀ t : ℕ, IsDiscreteHalfCircle (subgraphPhase H (fcaTrajectory G 5 X₀ t))) ∧
      (∀ t : ℕ, fcaTrajectory G 5 X₀ (t + 6) = fcaTrajectory G 5 X₀ t) ∧
      ¬ IsEventuallySynchronized (fcaTrajectory G 5 X₀) := by
  let π : Fin 600 → Fin 6 := fun i ↦ if h : i.val < 5 then ⟨i.val, by omega⟩ else ⟨5, by omega⟩
  have hπ : Function.Surjective π := fun w ↦
    ⟨⟨w.val, by omega⟩, by
      dsimp only [π]; split_ifs with h
      · exact Fin.ext rfl
      · have hw6 : w.val < 6 := w.isLt
        exact Fin.ext (by dsimp; omega)⟩
  let G : SimpleGraph (Fin 600) := twinBlowupGraph (cycleGraph 6) π
  let X₀ : Fin 600 → ZMod 5 := fcaCycleWaveInit 5 6 ∘ π
  let S : Set (Fin 600) := {i : Fin 600 | 5 ≤ i.val ∧ i.val < 5 + m}
  let H : G.Subgraph := (⊤ : G.Subgraph).induce S
  have hπS : ∀ i ∈ S, π i = ⟨5, by omega⟩ := fun i hi ↦ by
    have hi5 : 5 ≤ i.val := hi.1
    dsimp only [π]; exact dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hHconn : H.coe.Connected := by
    have : Nonempty H.verts := ⟨⟨⟨5, by omega⟩, by simp [H, S]; omega⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · exact huv ▸ .refl _
    · have hadj : H.coe.Adj u v := by
        rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.induce_adj]
        exact ⟨u.2, v.2, SimpleGraph.Subgraph.top_adj.mpr
          (Or.inr ⟨(hπS u.1 u.2).trans (hπS v.1 v.2).symm, fun h ↦ huv (Subtype.ext h)⟩)⟩
      exact hadj.reachable
  have hcard : H.verts.ncard = m := by
    change S.ncard = m
    rw [show S.ncard = (Finset.univ.filter fun i : Fin 600 ↦ 5 ≤ i.val ∧ i.val < 5 + m).card by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S]]
    have hbij : (Finset.univ.filter fun i : Fin 600 ↦ 5 ≤ i.val ∧ i.val < 5 + m) =
        (Finset.range m).image fun k ↦ ⟨(5 + k) % 600, Nat.mod_lt _ (by omega)⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨i.val - 5, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
      · rintro ⟨k, hk, h⟩
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    rw [hbij, Finset.card_image_of_injOn (fun a ha b hb h ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have := congrArg Fin.val h; dsimp at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega),
      Finset.card_range]
  have htraj : ∀ t : ℕ, fcaTrajectory G 5 X₀ t =
      fcaTrajectory (cycleGraph 6) 5 (fcaCycleWaveInit 5 6) t ∘ π :=
    fun t ↦ fcaTrajectory_twinBlowup hπ 5 (fcaCycleWaveInit 5 6) t
  have hsyncH : ∀ t : ℕ, IsSynchronized (subgraphPhase H (fcaTrajectory G 5 X₀ t)) := fun t u v ↦ by
    rw [subgraphPhase_apply, subgraphPhase_apply, htraj t]
    simp only [Function.comp_apply, hπS u.1 u.2, hπS v.1 v.2]
  refine ⟨G, X₀, H, twinBlowupGraph_connected connected_cycleGraph_add_one hπ, hHconn, hcard,
    hsyncH, fun t ↦ (hsyncH t).isDiscreteHalfCircle (by omega), fun t ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · rw [htraj (t + 6), htraj t,
      fcaTrajectory_fcaCycleWaveInit_periodic (κ := 5) (N := 6) (by omega) (by omega) dvd_rfl t]
  · refine not_isEventuallySynchronized_fcaCycleWaveInit (κ := 5) (N := 6)
      (by omega) (by omega) dvd_rfl ⟨T, fun t ht a b ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hπ a; obtain ⟨v, rfl⟩ := hπ b
    have := hT t ht u v
    rwa [htraj t] at this

/-- Question Q3 non-sufficiency for 5-color GHM on 600-node graphs: there exists a connected
600-node graph $G$, an initial 5-coloring $X_0$, and a connected induced subgraph $H$ covering
any $m$ vertices ($1 \le m \le 596$) such that $X_t|_H$ is synchronized at every time $t$, yet the
global GHM trajectory is 5-periodic and never synchronizes. -/
theorem ghm_q3_local_sync_not_global_sync_600 {m : ℕ} (hm1 : 1 ≤ m) (hm596 : m ≤ 596) :
    ∃ (G : SimpleGraph (Fin 600)) (X₀ : Fin 600 → ZMod 5) (H : G.Subgraph),
      G.Connected ∧
      H.coe.Connected ∧
      (H.verts.ncard = m) ∧
      (∀ t : ℕ, IsSynchronized (subgraphPhase H (ghmTrajectory G 5 X₀ t))) ∧
      (∀ t : ℕ, ghmTrajectory G 5 X₀ (t + 5) = ghmTrajectory G 5 X₀ t) ∧
      ¬ IsEventuallySynchronized (ghmTrajectory G 5 X₀) := by
  let π : Fin 600 → Fin 5 := fun i ↦ if h : i.val < 4 then ⟨i.val, by omega⟩ else ⟨4, by omega⟩
  have hπ : Function.Surjective π := fun w ↦
    ⟨⟨w.val, by omega⟩, by
      dsimp only [π]; split_ifs with h
      · exact Fin.ext rfl
      · have hw5 : w.val < 5 := w.isLt
        exact Fin.ext (by dsimp; omega)⟩
  let G : SimpleGraph (Fin 600) := twinBlowupGraph (cycleGraph 5) π
  let X₀ : Fin 600 → ZMod 5 := ghmCycleWaveInit 5 5 ∘ π
  let S : Set (Fin 600) := {i : Fin 600 | 4 ≤ i.val ∧ i.val < 4 + m}
  let H : G.Subgraph := (⊤ : G.Subgraph).induce S
  have hπS : ∀ i ∈ S, π i = ⟨4, by omega⟩ := fun i hi ↦ by
    have hi4 : 4 ≤ i.val := hi.1
    dsimp only [π]; exact dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hHconn : H.coe.Connected := by
    have : Nonempty H.verts := ⟨⟨⟨4, by omega⟩, by simp [H, S]; omega⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · exact huv ▸ .refl _
    · have hadj : H.coe.Adj u v := by
        rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.induce_adj]
        exact ⟨u.2, v.2, SimpleGraph.Subgraph.top_adj.mpr
          (Or.inr ⟨(hπS u.1 u.2).trans (hπS v.1 v.2).symm, fun h ↦ huv (Subtype.ext h)⟩)⟩
      exact hadj.reachable
  have hcard : H.verts.ncard = m := by
    change S.ncard = m
    rw [show S.ncard = (Finset.univ.filter fun i : Fin 600 ↦ 4 ≤ i.val ∧ i.val < 4 + m).card by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S]]
    have hbij : (Finset.univ.filter fun i : Fin 600 ↦ 4 ≤ i.val ∧ i.val < 4 + m) =
        (Finset.range m).image fun k ↦ ⟨(4 + k) % 600, Nat.mod_lt _ (by omega)⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨i.val - 4, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
      · rintro ⟨k, hk, h⟩
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    rw [hbij, Finset.card_image_of_injOn (fun a ha b hb h ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have := congrArg Fin.val h; dsimp at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega),
      Finset.card_range]
  have htraj : ∀ t : ℕ, ghmTrajectory G 5 X₀ t =
      ghmTrajectory (cycleGraph 5) 5 (ghmCycleWaveInit 5 5) t ∘ π :=
    fun t ↦ ghmTrajectory_twinBlowup hπ (by omega) (ghmCycleWaveInit 5 5) t
  have hsyncH : ∀ t : ℕ, IsSynchronized (subgraphPhase H (ghmTrajectory G 5 X₀ t)) := fun t u v ↦ by
    rw [subgraphPhase_apply, subgraphPhase_apply, htraj t]
    simp only [Function.comp_apply, hπS u.1 u.2, hπS v.1 v.2]
  refine ⟨G, X₀, H, twinBlowupGraph_connected connected_cycleGraph_add_one hπ, hHconn, hcard,
    hsyncH, fun t ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · rw [htraj (t + 5), htraj t,
      ghmTrajectory_cycleWaveInit_periodic (κ := 5) (N := 5) (by omega) (by omega) dvd_rfl t]
  · refine not_isEventuallySynchronized_ghmTrajectory_cycleWaveInit (κ := 5) (N := 5)
      (by omega) (by omega) dvd_rfl ⟨T, fun t ht a b ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hπ a; obtain ⟨v, rfl⟩ := hπ b
    have := hT t ht u v
    rwa [htraj t] at this

end SubgraphNonSufficiency

/-! ### Section 2: GraphLRCN Color Displacement Matrix Encoding (SI eq. (5)) -/

section DisplacementEncoding

/-- Discrete color displacement matrix characterization (SI eq. (5)): $\Delta(X)$ is symmetric with
zero diagonal, $\Delta(X)(i, j) \ne 0 \iff G.\mathrm{Adj}\,i\,j \land X(i) \ne X(j)$, and on any
connected graph $\Delta(X) = 0 \iff X$ is synchronized. -/
theorem colorDisplacement_properties {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Preconnected) {κ : ℕ} (X : V → ZMod κ) :
    (colorDisplacementZModMatrix G X).IsSymm ∧
    (colorDisplacementZModMatrix G X).diag = 0 ∧
    (∀ i j : V, colorDisplacementZModMatrix G X i j ≠ 0 ↔ G.Adj i j ∧ X i ≠ X j) ∧
    (colorDisplacementZModMatrix G X = 0 ↔ IsSynchronized X) :=
  ⟨isSymm_colorDisplacementZModMatrix G X,
   colorDisplacementZModMatrix_diag G X,
   fun i j ↦ colorDisplacementZModMatrix_ne_zero_iff G X i j,
   colorDisplacementZModMatrix_eq_zero_iff_isSynchronized hG X⟩

/-- Continuous $2\pi$-periodic displacement matrix characterization for the Kuramoto model
(SI eq. (5) for KM): symmetric, zero diagonal, nonzero iff adjacent with distinct phases in
$\mathbb{R}/2\pi\mathbb{Z}$, and vanishing on a connected graph iff synchronized. -/
theorem circleDisplacement_properties {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Preconnected) (X : V → AddCircle (2 * Real.pi)) :
    (circleDisplacementMatrix G (2 * Real.pi) X).IsSymm ∧
    (circleDisplacementMatrix G (2 * Real.pi) X).diag = 0 ∧
    (∀ i j : V, circleDisplacementMatrix G (2 * Real.pi) X i j ≠ 0 ↔ G.Adj i j ∧ X i ≠ X j) ∧
    (circleDisplacementMatrix G (2 * Real.pi) X = 0 ↔ IsSynchronized X) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact ⟨isSymm_circleDisplacementMatrix G (2 * Real.pi) X,
    circleDisplacementMatrix_diag G (2 * Real.pi) X,
    fun i j ↦ circleDisplacementMatrix_ne_zero_iff G (2 * Real.pi) X i j,
    circleDisplacementMatrix_eq_zero_iff_isSynchronized hG (2 * Real.pi) X⟩

/-- Centered-coloring invariance of $\Delta(X)$: replacing $X_t$ by the co-rotating centered
coloring $\bar{X}_t = X_t - t \pmod{\kappa}$ leaves the color displacement matrix unchanged. -/
theorem colorDisplacement_fcaCentered_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (t : ℕ) (X : V → ZMod κ) :
    colorDisplacementZModMatrix G (fcaCentered κ t X) = colorDisplacementZModMatrix G X := by
  rw [fcaCentered_def, colorDisplacementZModMatrix_sub_const]

/-- Bandwidth-reordering invariance (reverse Cuthill–McKee permutation conjugation): conjugating
$\Delta(X)$ by any vertex relabeling $e : W \simeq V$ preserves vanishing and synchronization. -/
theorem colorDisplacement_relabeling_eq_zero_iff {V W : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} (X : V → ZMod κ) (e : W ≃ V) :
    (colorDisplacementMatrix G X).submatrix e e = 0 ↔ colorDisplacementMatrix G X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  ext i j
  have := congrFun (congrFun h (e.symm i)) (e.symm j)
  simpa [Matrix.submatrix_apply] using this

end DisplacementEncoding

end Papers.arxiv_2012_14048
