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

public import PaperLib.Dynamics.Flow.CoupledOscillator.PhaseConfig
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Greenberg–Hastings Excitable Cellular Automaton: Dynamics, Quiescence, and Half-Circle Failure

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
$\kappa$-color Greenberg–Hastings model (GHM), absorbing quiescence and synchronized extinction,
counterexamples to the synchronization-characterization converse, and failure of discrete open
half-circle concentration on cycles, from Bassi–Yim–Kodukula–Vendrow–Zhu–Lyu, *Learning to predict
synchronization of coupled oscillators on randomly generated graphs* (`arXiv:2012.14048v1`).
Finite-time extinction on paths/acyclic graphs and periodic waves on $K_n$ and $C_n$ are proved in
`GreenbergHastingsExtinction`.

## Main declarations

- `Papers.arxiv_2012_14048.ghmIsExcited`, `Papers.arxiv_2012_14048.ghmStep`,
  `Papers.arxiv_2012_14048.ghmTrajectory`
- `Papers.arxiv_2012_14048.ghmStep_zero`, `Papers.arxiv_2012_14048.IsSynchronized.ghmStep`,
  `Papers.arxiv_2012_14048.tendsto_syncIndicator_ghmTrajectory`,
  `Papers.arxiv_2012_14048.ghmTrajectory_eq_zero_of_isSynchronized`,
  `Papers.arxiv_2012_14048.isEventuallySynchronized_ghmTrajectory_iff_eventually_zero`,
  `Papers.arxiv_2012_14048.ghm_sync_iff_zero_converse_counterexample`,
  `Papers.arxiv_2012_14048.ghm_sync_iff_zero_converse_counterexample_pathTwo_five`
- `Papers.arxiv_2012_14048.ghmHalfCircleWaveInit`,
  `Papers.arxiv_2012_14048.isDiscreteHalfCircle_ghmHalfCircleWaveInit`,
  `Papers.arxiv_2012_14048.ghmHalfCircleWaveInit_lt_half_consecutive`,
  `Papers.arxiv_2012_14048.not_isEventuallySynchronized_ghmTrajectory_halfCircleWave`,
  `Papers.arxiv_2012_14048.ghm_halfCircle_failure_five`

## Source correspondence (`arXiv:2012.14048v1`)

- SI eq. (4) (`arxiv.tex`, lines 724–730): `ghmIsExcited`, `ghmStep`, `ghmTrajectory`.
- SI synchronization remark (`arxiv.tex`, line 731): forward direction
  `ghmTrajectory_eq_zero_of_isSynchronized` / `ghmTrajectory_eq_zero_of_isSynchronized_add_kappa`,
  repaired equivalence `isEventuallySynchronized_ghmTrajectory_iff_eventually_zero`, and converse
  counterexamples `ghm_sync_iff_zero_converse_counterexample` and
  `ghm_sync_iff_zero_converse_counterexample_pathTwo_five`.
- Methods half-circle concentration remark (`arxiv.tex`, line 237):
  `isDiscreteHalfCircle_ghmHalfCircleWaveInit`, `ghmHalfCircleWaveInit_lt_half_consecutive`,
  `not_isEventuallySynchronized_ghmTrajectory_halfCircleWave`, `ghm_halfCircle_failure_five`.
-/

public section

namespace Papers.arxiv_2012_14048

open PaperLib.Dynamics SimpleGraph

/-! ### Auxiliary modular arithmetic helpers -/

private lemma one_ne_zero_zmod {κ : ℕ} (hκ : 2 ≤ κ) : (1 : ZMod κ) ≠ 0 := by
  have : Fact (1 < κ) := ⟨by omega⟩
  exact one_ne_zero

private lemma two_ne_zero_zmod {κ : ℕ} (hκ : 3 ≤ κ) : (2 : ZMod κ) ≠ 0 := by
  have : NeZero κ := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  have h2 : ((2 : ZMod κ)).val = 2 := by
    change ((2 : ℕ) : ZMod κ).val = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < κ)]
  rw [h2, ZMod.val_zero] at hval
  omega

private lemma neg_one_ne_zero_zmod {κ : ℕ} (hκ : 2 ≤ κ) : (-1 : ZMod κ) ≠ 0 := by
  intro h
  exact one_ne_zero_zmod hκ (neg_eq_zero.mp h)

private lemma neg_one_ne_one_zmod {κ : ℕ} (hκ : 3 ≤ κ) : (-1 : ZMod κ) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod κ) = 0 := by
    calc (2 : ZMod κ) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [h]
      _ = 0 := add_neg_cancel 1
  exact two_ne_zero_zmod hκ h2

private lemma val_natCast_of_lt {κ m : ℕ} (hm : m < κ) : ((m : ZMod κ)).val = m := by
  have : NeZero κ := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm]

private lemma natCast_ne_zero_of_pos_lt {κ m : ℕ} (hpos : 0 < m) (hlt : m < κ) :
    (m : ZMod κ) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

/-! ### Section 1: Greenberg–Hastings Model -/

section Model

variable {V V' : Type*}

/-- Vertex $v$ is rested ($X(v) = 0$) and has an excited neighbor ($X(u) = 1$) in $G$. -/
def ghmIsExcited (G : SimpleGraph V) (κ : ℕ) (X : V → ZMod κ) (v : V) : Prop :=
  X v = 0 ∧ ∃ u : V, G.Adj v u ∧ X u = 1

/-- Definitional unfolding of `ghmIsExcited`. -/
theorem ghmIsExcited_def (G : SimpleGraph V) (κ : ℕ) (X : V → ZMod κ) (v : V) :
    ghmIsExcited G κ X v ↔ X v = 0 ∧ ∃ u : V, G.Adj v u ∧ X u = 1 := by
  rfl

/-- `ghmIsExcited` is equivariant under graph isomorphisms. -/
theorem ghmIsExcited_comp_iso {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G' ≃g G)
    (κ : ℕ) (X : V → ZMod κ) (v : V') :
    ghmIsExcited G' κ (X ∘ f) v ↔ ghmIsExcited G κ X (f v) :=
  and_congr_right fun _ ↦
    ⟨fun ⟨u, hadj, hu⟩ ↦ ⟨f u, f.map_adj_iff.mpr hadj, hu⟩,
     fun ⟨u, hadj, hu⟩ ↦ ⟨f.symm u, by rw [← f.map_adj_iff]; simpa using hadj, by simpa using hu⟩⟩

/-- One-step update map of the $\kappa$-color Greenberg–Hastings cellular automaton on $G$:
a rested vertex ($0$) becomes excited ($1$) if adjacent to an excited vertex and stays $0$
otherwise, while every non-rested vertex advances by $+1 \bmod \kappa$. -/
noncomputable def ghmStep (G : SimpleGraph V) (κ : ℕ) (X : V → ZMod κ) (v : V) : ZMod κ := by
  classical
  exact if X v = 0 then (if ∃ u : V, G.Adj v u ∧ X u = 1 then 1 else 0) else X v + 1

/-- Pointwise definitional unfolding of `ghmStep` under a decidability instance on neighbor
excitation. -/
theorem ghmStep_def (G : SimpleGraph V) (κ : ℕ) (X : V → ZMod κ) (v : V)
    [Decidable (∃ u : V, G.Adj v u ∧ X u = 1)] :
    ghmStep G κ X v =
      if X v = 0 then (if ∃ u : V, G.Adj v u ∧ X u = 1 then 1 else 0) else X v + 1 := by
  rw [ghmStep]; congr

/-- A rested vertex with an excited neighbor transitions to color $1$ under `ghmStep`. -/
theorem ghmStep_of_zero_excited {G : SimpleGraph V} {κ : ℕ} {X : V → ZMod κ} {v : V}
    (hv : X v = 0) (hexc : ∃ u : V, G.Adj v u ∧ X u = 1) :
    ghmStep G κ X v = 1 := by
  classical
  rw [ghmStep_def]; simp [hv, hexc]

/-- A rested vertex with no excited neighbor remains at color $0$ under `ghmStep`. -/
theorem ghmStep_of_zero_not_excited {G : SimpleGraph V} {κ : ℕ} {X : V → ZMod κ} {v : V}
    (hv : X v = 0) (hne : ∀ u : V, G.Adj v u → X u ≠ 1) :
    ghmStep G κ X v = 0 := by
  classical
  rw [ghmStep_def]
  have hno : ¬ ∃ u : V, G.Adj v u ∧ X u = 1 := fun ⟨u, hadj, hu⟩ ↦ hne u hadj hu
  simp [hv, hno]

/-- A non-rested vertex advances by $+1 \bmod \kappa$ under `ghmStep`. -/
theorem ghmStep_of_ne_zero {G : SimpleGraph V} {κ : ℕ} {X : V → ZMod κ} {v : V}
    (hv : X v ≠ 0) :
    ghmStep G κ X v = X v + 1 := by
  classical
  rw [ghmStep_def]; simp [hv]

/-- `ghmStep` is equivariant under graph isomorphisms $f : G' \simeq_g G$. -/
theorem ghmStep_comp_iso {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G' ≃g G)
    (κ : ℕ) (X : V → ZMod κ) :
    ghmStep G' κ (X ∘ f) = ghmStep G κ X ∘ f := by
  ext v; simp only [Function.comp_apply]
  by_cases hv : X (f v) = 0
  · by_cases hexc : ∃ u : V, G.Adj (f v) u ∧ X u = 1
    · have h2 := (ghmIsExcited_comp_iso f κ X v).mpr ⟨hv, hexc⟩
      rw [ghmStep_of_zero_excited h2.1 h2.2, ghmStep_of_zero_excited hv hexc]
    · have hno : ∀ u : V, G.Adj (f v) u → X u ≠ 1 := fun u hadj hu ↦ hexc ⟨u, hadj, hu⟩
      have hno' : ∀ u : V', G'.Adj v u → (X ∘ f) u ≠ 1 :=
        fun u hadj hu ↦ hexc ⟨f u, f.map_adj_iff.mpr hadj, hu⟩
      have hfv : (X ∘ f) v = 0 := hv
      rw [ghmStep_of_zero_not_excited hfv hno', ghmStep_of_zero_not_excited hv hno]
  · have hfv : (X ∘ f) v ≠ 0 := hv
    rw [ghmStep_of_ne_zero hfv, ghmStep_of_ne_zero hv]; rfl

/-- Discrete-time trajectory $t \mapsto \mathrm{GHM}_{G, \kappa}^t(X_0)$ of the $\kappa$-color
Greenberg–Hastings cellular automaton from initial coloring $X_0$. -/
noncomputable def ghmTrajectory (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) (t : ℕ) :
    V → ZMod κ :=
  (ghmStep G κ)^[t] X₀

/-- Definitional unfolding of `ghmTrajectory`. -/
theorem ghmTrajectory_def (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) (t : ℕ) :
    ghmTrajectory G κ X₀ t = (ghmStep G κ)^[t] X₀ := by rfl

/-- At time $t = 0$, `ghmTrajectory` equals the initial configuration $X_0$. -/
@[simp, grind =]
theorem ghmTrajectory_zero (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) :
    ghmTrajectory G κ X₀ 0 = X₀ := by rfl

/-- One-step recursion for `ghmTrajectory`. -/
@[simp, grind =]
theorem ghmTrajectory_succ (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) (t : ℕ) :
    ghmTrajectory G κ X₀ (t + 1) = ghmStep G κ (ghmTrajectory G κ X₀ t) :=
  Function.iterate_succ_apply' (ghmStep G κ) t X₀

/-- Semigroup property $X_{s + t} = \mathrm{GHM}_{G, \kappa}^t(X_s)$ of `ghmTrajectory`. -/
theorem ghmTrajectory_add (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) (s t : ℕ) :
    ghmTrajectory G κ X₀ (s + t) = ghmTrajectory G κ (ghmTrajectory G κ X₀ s) t := by
  rw [ghmTrajectory_def, add_comm, Function.iterate_add_apply]; rfl

/-- `ghmTrajectory` is equivariant under graph isomorphisms $f : G' \simeq_g G$. -/
theorem ghmTrajectory_comp_iso {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G' ≃g G)
    (κ : ℕ) (X₀ : V → ZMod κ) (t : ℕ) :
    ghmTrajectory G' κ (X₀ ∘ f) t = ghmTrajectory G κ X₀ t ∘ f := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ghmTrajectory_succ, ghmTrajectory_succ, ih, ghmStep_comp_iso]

end Model

/-! ### Section 2: Absorbing Quiescence, Synchronized Extinction, and Converse Counterexample -/

section QuiescenceAndSync

variable {V : Type*}

/-- The all-zero quiescent configuration is a fixed point of `ghmStep` for every $\kappa \ge 2$. -/
theorem ghmStep_zero (G : SimpleGraph V) {κ : ℕ} (hκ : 2 ≤ κ) :
    ghmStep G κ (0 : V → ZMod κ) = 0 := by
  ext v; exact ghmStep_of_zero_not_excited rfl fun _ _ ↦ (one_ne_zero_zmod hκ).symm

/-- Starting from the all-zero configuration, the trajectory stays identically zero for every
$\kappa \ge 2$. -/
theorem ghmTrajectory_zero_init (G : SimpleGraph V) {κ : ℕ} (hκ : 2 ≤ κ) (t : ℕ) :
    ghmTrajectory G κ (0 : V → ZMod κ) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ghmTrajectory_succ, ih, ghmStep_zero G hκ]

/-- Synchronization is preserved by a single step of `ghmStep`. -/
theorem IsSynchronized.ghmStep {G : SimpleGraph V} {κ : ℕ} {X : V → ZMod κ}
    (hX : IsSynchronized X) :
    IsSynchronized (ghmStep G κ X) := by
  by_cases hV : Nonempty V
  · obtain ⟨c, hc⟩ := isSynchronized_iff_exists_const.mp hX
    by_cases hc0 : c = 0
    · by_cases h01 : (0 : ZMod κ) = 1
      · have hsub : Subsingleton (ZMod κ) := subsingleton_of_zero_eq_one h01
        exact isSynchronized_of_subsingleton_codomain _
      · intro u v
        have hstep : ∀ w : V, Papers.arxiv_2012_14048.ghmStep G κ X w = 0 := fun w ↦
          ghmStep_of_zero_not_excited (G := G) (X := X) (v := w) (by rw [hc w, hc0])
            fun z _ ↦ by rw [hc z, hc0]; exact h01
        rw [hstep u, hstep v]
    · intro u v
      rw [ghmStep_of_ne_zero (by rw [hc u]; exact hc0),
        ghmStep_of_ne_zero (by rw [hc v]; exact hc0), hc u, hc v]
  · rw [not_nonempty_iff] at hV; exact isSynchronized_of_subsingleton _

/-- Synchronization is forward-invariant along `ghmTrajectory`. -/
theorem IsSynchronized.ghmTrajectory {G : SimpleGraph V} {κ : ℕ} {X₀ : V → ZMod κ}
    {s : ℕ} (hs : IsSynchronized (ghmTrajectory G κ X₀ s)) {t : ℕ} (ht : s ≤ t) :
    IsSynchronized (ghmTrajectory G κ X₀ t) := by
  induction t, ht using Nat.le_induction with
  | base => exact hs
  | succ k _ ih => rw [ghmTrajectory_succ]; exact IsSynchronized.ghmStep ih

/-- The time-$T$ synchronization indicator converges along any Greenberg–Hastings trajectory to
its eventual-synchronization indicator. -/
theorem tendsto_syncIndicator_ghmTrajectory (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) :
    Filter.Tendsto (fun T ↦ syncIndicator (ghmTrajectory G κ X₀ T)) Filter.atTop
      (nhds (eventuallySyncIndicator (ghmTrajectory G κ X₀))) :=
  tendsto_syncIndicator_atTop fun t ht ↦ by
    rw [ghmTrajectory_succ]; exact IsSynchronized.ghmStep ht

/-- If a Greenberg–Hastings trajectory with $\kappa \ge 2$ is synchronized at time $s$, then it is
identically zero for all $t \ge s + \kappa - 1$. -/
theorem ghmTrajectory_eq_zero_of_isSynchronized {G : SimpleGraph V} {κ : ℕ} (hκ : 2 ≤ κ)
    {X₀ : V → ZMod κ} {s : ℕ} (hs : IsSynchronized (ghmTrajectory G κ X₀ s))
    {t : ℕ} (ht : s + κ - 1 ≤ t) :
    ghmTrajectory G κ X₀ t = 0 := by
  by_cases hV : Nonempty V
  · obtain ⟨c, hc⟩ := isSynchronized_iff_exists_const.mp hs
    have : NeZero κ := ⟨by omega⟩
    have hrlt : c.val < κ := ZMod.val_lt c
    rcases Nat.eq_zero_or_pos c.val with hr0 | hrpos
    · have hc0 : c = 0 := (ZMod.val_eq_zero c).mp hr0
      have hXs : ghmTrajectory G κ X₀ s = 0 := funext fun v ↦ by rw [hc v, hc0]; rfl
      rw [← Nat.add_sub_of_le (show s ≤ t by omega), ghmTrajectory_add, hXs,
        ghmTrajectory_zero_init G hκ]
    · have hstep_const : ∀ j ≤ κ - c.val,
          ghmTrajectory G κ X₀ (s + j) = fun _ ↦ ((c.val + j : ℕ) : ZMod κ) := by
        intro j hj; induction j with
        | zero => ext v; simpa [ZMod.natCast_zmod_val] using hc v
        | succ j ih =>
          rw [← Nat.add_assoc, ghmTrajectory_succ, ih (by omega)]
          ext v
          have hne : (fun _ : V ↦ ((c.val + j : ℕ) : ZMod κ)) v ≠ 0 :=
            natCast_ne_zero_of_pos_lt (by omega) (by omega)
          rw [ghmStep_of_ne_zero (G := G) (X := fun _ ↦ ((c.val + j : ℕ) : ZMod κ)) hne]
          push_cast; ring
      have hzero_at : ghmTrajectory G κ X₀ (s + (κ - c.val)) = 0 := by
        rw [hstep_const (κ - c.val) le_rfl]; ext v
        rw [Nat.add_sub_of_le hrlt.le, ZMod.natCast_self]; rfl
      rw [← Nat.add_sub_of_le (show s + (κ - c.val) ≤ t by omega), ghmTrajectory_add, hzero_at,
        ghmTrajectory_zero_init G hκ]
  · rw [not_nonempty_iff] at hV; ext v; exact hV.elim v

/-- If a Greenberg–Hastings trajectory with $\kappa \ge 2$ is synchronized at time $s$, then it is
identically zero for all $t \ge s + \kappa$. -/
theorem ghmTrajectory_eq_zero_of_isSynchronized_add_kappa {G : SimpleGraph V} {κ : ℕ}
    (hκ : 2 ≤ κ) {X₀ : V → ZMod κ} {s : ℕ} (hs : IsSynchronized (ghmTrajectory G κ X₀ s))
    {t : ℕ} (ht : s + κ ≤ t) :
    ghmTrajectory G κ X₀ t = 0 :=
  ghmTrajectory_eq_zero_of_isSynchronized hκ hs (by omega)

/-- For $\kappa \ge 2$, a Greenberg–Hastings trajectory eventually synchronizes if and only if it
eventually extinguishes to the all-zero state. -/
theorem isEventuallySynchronized_ghmTrajectory_iff_eventually_zero (G : SimpleGraph V)
    {κ : ℕ} (hκ : 2 ≤ κ) (X₀ : V → ZMod κ) :
    IsEventuallySynchronized (ghmTrajectory G κ X₀) ↔
      ∃ t₀ : ℕ, ∀ t ≥ t₀, ghmTrajectory G κ X₀ t = 0 :=
  ⟨fun ⟨S, hS⟩ ↦
    ⟨S + κ - 1, fun _ ht ↦ ghmTrajectory_eq_zero_of_isSynchronized hκ (hS S le_rfl) ht⟩,
   fun ⟨t₀, ht₀⟩ ↦ ⟨t₀, fun t ht ↦ by rw [ht₀ t ht]; exact isSynchronized_const (0 : ZMod κ)⟩⟩

/-- On any graph with at least two vertices and any $\kappa \ge 3$, a single refractory vertex at
color $-1$ with all other vertices rested is not synchronized yet extinguishes to $0$ in one step
(and hence vanishes for all $t \ge \kappa$). -/
theorem ghm_sync_iff_zero_converse_counterexample (G : SimpleGraph V) [Nontrivial V]
    {κ : ℕ} (hκ : 3 ≤ κ) :
    ∃ X₀ : V → ZMod κ,
      ¬ IsSynchronized X₀ ∧
      (∀ t ≥ 1, ghmTrajectory G κ X₀ t = 0) ∧
      (∀ t ≥ 0 + κ, ghmTrajectory G κ X₀ t = 0) := by
  classical
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  let X₀ : V → ZMod κ := fun v ↦ if v = v₀ then (-1 : ZMod κ) else 0
  have hstep : ghmStep G κ X₀ = 0 := by
    ext v; by_cases hv : v = v₀
    · subst hv
      rw [ghmStep_of_ne_zero (by simp [X₀, neg_one_ne_zero_zmod (by omega : 2 ≤ κ)])]
      simp [X₀]
    · refine ghmStep_of_zero_not_excited (by simp [X₀, hv]) fun u _ ↦ ?_
      dsimp only [X₀]; split_ifs
      · exact neg_one_ne_one_zmod hκ
      · exact (one_ne_zero_zmod (by omega)).symm
  have h1 : ∀ t ≥ 1, ghmTrajectory G κ X₀ t = 0 := fun t ht ↦ by
    rw [← Nat.add_sub_of_le ht, ghmTrajectory_add, ghmTrajectory_succ, ghmTrajectory_zero,
      hstep, ghmTrajectory_zero_init G (by omega)]
  refine ⟨X₀, fun hsync ↦ ?_, h1, fun t ht ↦ h1 t (by omega)⟩
  have heq := hsync v₀ v₁; simp only [X₀, ↓reduceIte, hne.symm] at heq
  exact neg_one_ne_zero_zmod (by omega) heq

/-- Concrete witness on the connected two-vertex path $P_2$ with $\kappa = 5$: $X_0 = (4, 0)$ is
not synchronized yet satisfies $X_t = 0$ for all $t \ge 1$ (and in particular for all $t \ge 5$). -/
theorem ghm_sync_iff_zero_converse_counterexample_pathTwo_five :
    (pathGraph 2).Connected ∧
    ¬ IsSynchronized (![(4 : ZMod 5), 0]) ∧
    (∀ t ≥ 1, ghmTrajectory (pathGraph 2) 5 (![(4 : ZMod 5), 0]) t = 0) ∧
    (∀ t ≥ 5, ghmTrajectory (pathGraph 2) 5 (![(4 : ZMod 5), 0]) t = 0) := by
  have hstep : ghmStep (pathGraph 2) 5 (![(4 : ZMod 5), 0]) = 0 := by
    ext i; fin_cases i
    · rw [ghmStep_of_ne_zero (by decide)]; decide
    · refine ghmStep_of_zero_not_excited rfl fun u _ ↦ ?_; fin_cases u <;> decide
  have h1 : ∀ t ≥ 1, ghmTrajectory (pathGraph 2) 5 (![(4 : ZMod 5), 0]) t = 0 := fun t ht ↦ by
    rw [← Nat.add_sub_of_le ht, ghmTrajectory_add, ghmTrajectory_succ, ghmTrajectory_zero,
      hstep, ghmTrajectory_zero_init (pathGraph 2) (by omega)]
  exact ⟨connected_pathGraph_add_one 1, fun hsync ↦ absurd (hsync 0 1) (by decide),
    h1, fun t ht ↦ h1 t (by omega)⟩

end QuiescenceAndSync

/-! ### Section 3: Failure of Discrete Half-Circle Concentration on Cycles -/

section HalfCircleFailure

private lemma fin_sub_one_cast_zmod {κ : ℕ} (hκ : 2 ≤ κ) (i : Fin κ) :
    (((i - ⟨1 % κ, Nat.mod_lt 1 (by omega)⟩).val : ℕ) : ZMod κ) = (i.val : ZMod κ) - 1 := by
  let oneFin : Fin κ := ⟨1 % κ, Nat.mod_lt 1 (by omega)⟩
  have h1val : oneFin.val = 1 := by
    change 1 % κ = 1
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hi0 : i.val = 0
  · have hlt : i < oneFin := by rw [Fin.lt_def, hi0, h1val]; omega
    have hsub : (i - oneFin).val = κ - 1 := by
      rw [Fin.coe_sub_iff_lt.mpr hlt, hi0, h1val]; omega
    change (((i - oneFin).val : ℕ) : ZMod κ) = (i.val : ZMod κ) - 1
    rw [hsub, hi0, Nat.cast_zero, zero_sub, Nat.cast_sub (by omega : 1 ≤ κ),
      ZMod.natCast_self, Nat.cast_one, zero_sub]
  · have hle : oneFin ≤ i := by rw [Fin.le_def, h1val]; omega
    have hsub : (i - oneFin).val = i.val - 1 := by
      rw [Fin.coe_sub_iff_le.mpr hle, h1val]
    change (((i - oneFin).val : ℕ) : ZMod κ) = (i.val : ZMod κ) - 1
    rw [hsub, Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]

private lemma cycleGraph_adj_sub_one_fin {κ : ℕ} (hκ : 2 ≤ κ) (i : Fin κ) :
    (cycleGraph κ).Adj i (i - ⟨1 % κ, Nat.mod_lt 1 (by omega)⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, κ = m + 2 := ⟨κ - 2, by omega⟩
  rw [cycleGraph_adj]; left
  have h1 : (⟨1 % (m + 2), Nat.mod_lt 1 (by omega)⟩ : Fin (m + 2)) = 1 := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
  rw [h1]; simp

private lemma ghmStep_cycleWave {κ : ℕ} (hκ : 2 ≤ κ) (c : ZMod κ) :
    ghmStep (cycleGraph κ) κ (fun i : Fin κ ↦ -(i.val : ZMod κ) + c) =
      fun i : Fin κ ↦ -(i.val : ZMod κ) + (c + 1) := by
  let oneFin : Fin κ := ⟨1 % κ, Nat.mod_lt 1 (by omega)⟩
  let f : Fin κ → ZMod κ := fun j ↦ -(j.val : ZMod κ) + c
  ext i
  change ghmStep (cycleGraph κ) κ f i = -(i.val : ZMod κ) + (c + 1)
  by_cases hi : -(i.val : ZMod κ) + c = 0
  · have hzero : f i = 0 := hi
    have hexc : ∃ u : Fin κ, (cycleGraph κ).Adj i u ∧ f u = 1 := by
      refine ⟨i - oneFin, cycleGraph_adj_sub_one_fin hκ i, ?_⟩
      change -(((i - oneFin).val : ℕ) : ZMod κ) + c = 1
      rw [fin_sub_one_cast_zmod hκ i]
      calc -((i.val : ZMod κ) - 1) + c = (-(i.val : ZMod κ) + c) + 1 := by ring
        _ = 1 := by rw [hi, zero_add]
    rw [ghmStep_of_zero_excited hzero hexc]
    calc (1 : ZMod κ) = 0 + 1 := (zero_add 1).symm
      _ = (-(i.val : ZMod κ) + c) + 1 := by rw [hi]
      _ = -(i.val : ZMod κ) + (c + 1) := by ring
  · have hnz : f i ≠ 0 := hi
    rw [ghmStep_of_ne_zero hnz]; dsimp only [f]; ring

/-- Initial $\kappa$-color configuration $(2, 1, 0, \dots, 0)$ on `cycleGraph κ`, concentrated in
the three-color arc $\{0, 1, 2\}$ yet launching a permanent traveling wave for $\kappa \ge 5$. -/
def ghmHalfCircleWaveInit (κ : ℕ) (i : Fin κ) : ZMod κ :=
  if i.val = 0 then 2 else if i.val = 1 then 1 else 0

/-- Definitional unfolding of `ghmHalfCircleWaveInit`. -/
theorem ghmHalfCircleWaveInit_def (κ : ℕ) (i : Fin κ) :
    ghmHalfCircleWaveInit κ i = if i.val = 0 then 2 else if i.val = 1 then 1 else 0 := by rfl

/-- For $\kappa \ge 5$, `ghmHalfCircleWaveInit κ` lies in a discrete open half-circle (base color
$0$, arc length $d = 2$ with $2d < \kappa$). -/
theorem isDiscreteHalfCircle_ghmHalfCircleWaveInit {κ : ℕ} (hκ : 5 ≤ κ) :
    IsDiscreteHalfCircle (ghmHalfCircleWaveInit κ) := by
  refine ⟨0, 2, by omega, fun i ↦ ?_⟩
  rw [ghmHalfCircleWaveInit_def]; split_ifs
  · exact ⟨2, le_rfl, by simp⟩
  · exact ⟨1, by omega, by simp⟩
  · exact ⟨0, by omega, by simp⟩

/-- For $\kappa \ge 7$, `ghmHalfCircleWaveInit κ` uses only $m = 3$ consecutive colors with
$2m < \kappa$. -/
theorem ghmHalfCircleWaveInit_lt_half_consecutive {κ : ℕ} (hκ : 7 ≤ κ) :
    ∃ (a : ZMod κ) (m : ℕ), 2 * m < κ ∧
      ∀ i : Fin κ, ∃ k < m, ghmHalfCircleWaveInit κ i = a + (k : ZMod κ) := by
  refine ⟨0, 3, by omega, fun i ↦ ?_⟩
  rw [ghmHalfCircleWaveInit_def]; split_ifs
  · exact ⟨2, by omega, by simp⟩
  · exact ⟨1, by omega, by simp⟩
  · exact ⟨0, by omega, by simp⟩

/-- Transient evolution of `ghmHalfCircleWaveInit κ` on `cycleGraph κ` for $t \le \kappa - 3$. -/
theorem ghmTrajectory_halfCircleWave_of_le {κ : ℕ} (hκ : 5 ≤ κ) {t : ℕ} (ht : t ≤ κ - 3)
    (i : Fin κ) :
    ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) t i =
      if i.val ≤ t + 1 then ((t + 2 - i.val : ℕ) : ZMod κ) else 0 := by
  induction t generalizing i with
  | zero =>
    rw [ghmTrajectory_zero, ghmHalfCircleWaveInit_def]
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · simp [h0, h1, show ¬ i.val ≤ 1 by omega]
  | succ t ih =>
    have hfun : ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) t =
        fun j : Fin κ ↦ if j.val ≤ t + 1 then ((t + 2 - j.val : ℕ) : ZMod κ) else 0 :=
      funext (ih (by omega))
    rw [ghmTrajectory_succ, hfun]
    let f : Fin κ → ZMod κ :=
      fun j ↦ if j.val ≤ t + 1 then ((t + 2 - j.val : ℕ) : ZMod κ) else 0
    change ghmStep (cycleGraph κ) κ f i =
      if i.val ≤ t + 1 + 1 then ((t + 1 + 2 - i.val : ℕ) : ZMod κ) else 0
    have h1_iff : ∀ u : Fin κ, f u = 1 ↔ u.val = t + 1 := by
      intro u; dsimp only [f]; constructor
      · intro hu
        split_ifs at hu with hle
        · have hval := congrArg ZMod.val hu
          rw [val_natCast_of_lt (by omega : t + 2 - u.val < κ),
            show ((1 : ZMod κ)).val = 1 by
              simpa using val_natCast_of_lt (by omega : 1 < κ)] at hval
          omega
        · exact absurd hu.symm (one_ne_zero_zmod (by omega))
      · intro hu
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : u.val ≤ t + 1) h), hu]; simp
    by_cases hi1 : i.val ≤ t + 1
    · have hne : f i ≠ 0 := by
        dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h)]
        exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
      rw [ghmStep_of_ne_zero hne,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.val ≤ t + 1 + 1) h)]
      dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h)]
      rw [show t + 1 + 2 - i.val = (t + 2 - i.val) + 1 by omega, Nat.cast_add, Nat.cast_one]
    · by_cases hi2 : i.val = t + 2
      · have hi0 : f i = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)
        have hexc : ∃ u : Fin κ, (cycleGraph κ).Adj i u ∧ f u = 1 := by
          refine ⟨⟨t + 1, by omega⟩, ?_, (h1_iff ⟨t + 1, by omega⟩).mpr rfl⟩
          rw [cycleGraph_adj']; left
          have hle : (⟨t + 1, by omega⟩ : Fin κ) ≤ i := by rw [Fin.le_def]; simp [hi2]
          rw [Fin.coe_sub_iff_le.mpr hle]; simp [hi2]
        rw [ghmStep_of_zero_excited hi0 hexc,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.val ≤ t + 1 + 1) h),
          show t + 1 + 2 - i.val = 1 by omega, Nat.cast_one]
      · have hi0 : f i = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)
        rw [ghmStep_of_zero_not_excited hi0,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ i.val ≤ t + 1 + 1))]
        intro u hadj hu1
        have huval : u.val = t + 1 := (h1_iff u).mp hu1
        rw [cycleGraph_adj'] at hadj
        rcases hadj with hiu | hui
        · rcases Nat.lt_or_ge i.val u.val with hlt | hge
          · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hiu; omega
          · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hge)] at hiu; omega
        · rcases Nat.lt_or_ge u.val i.val with hlt | hge
          · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hui; omega
          · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hge)] at hui; omega

/-- For $t \ge \kappa - 3$ ($\kappa \ge 5$), the trajectory from `ghmHalfCircleWaveInit κ` on
`cycleGraph κ` forms a uniform rotating traveling wave $X_t(i) = -i + (t + 2) \pmod{\kappa}$. -/
theorem ghmTrajectory_halfCircleWave_of_ge {κ : ℕ} (hκ : 5 ≤ κ) {t : ℕ} (ht : κ - 3 ≤ t)
    (i : Fin κ) :
    ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) t i =
      -(i.val : ZMod κ) + ((t + 2 : ℕ) : ZMod κ) := by
  have hbase : ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) (κ - 3) =
      fun j : Fin κ ↦ -(j.val : ZMod κ) + (((κ - 3) + 2 : ℕ) : ZMod κ) := by
    ext j; rw [ghmTrajectory_halfCircleWave_of_le hκ le_rfl j]
    by_cases hj : j.val ≤ κ - 3 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Nat.cast_sub (by omega : j.val ≤ κ - 3 + 2)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      rw [show j.val = κ - 1 by omega, show κ - 3 + 2 = κ - 1 by omega, neg_add_cancel]
  have hrec : ∀ m : ℕ,
      ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) (κ - 3 + m) =
        fun j : Fin κ ↦ -(j.val : ZMod κ) + (((κ - 3 + m) + 2 : ℕ) : ZMod κ) := by
    intro m; induction m with
    | zero => simpa using hbase
    | succ m ih =>
      rw [← Nat.add_assoc, ghmTrajectory_succ, ih, ghmStep_cycleWave (by omega)]
      ext j; push_cast; ring
  have heq := congrFun (hrec (t - (κ - 3))) i
  rwa [Nat.add_sub_of_le ht] at heq

/-- For $t \ge \kappa - 3$ ($\kappa \ge 5$), the trajectory from `ghmHalfCircleWaveInit κ` rotates
by one vertex per step around `cycleGraph κ`. -/
theorem ghmTrajectory_halfCircleWave_succ_shift {κ : ℕ} (hκ : 5 ≤ κ) {t : ℕ} (ht : κ - 3 ≤ t)
    (i : Fin κ) :
    ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) (t + 1) i =
      ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) t
        (i - ⟨1 % κ, Nat.mod_lt 1 (by omega)⟩) := by
  have ht1 : κ - 3 ≤ t + 1 := Nat.le_trans ht (Nat.le_succ t)
  rw [ghmTrajectory_halfCircleWave_of_ge hκ ht1 i,
    ghmTrajectory_halfCircleWave_of_ge hκ ht (i - ⟨1 % κ, Nat.mod_lt 1 (by omega)⟩),
    fin_sub_one_cast_zmod (by omega) i]
  push_cast; ring

/-- For $t \ge \kappa - 3$ ($\kappa \ge 5$), the trajectory from `ghmHalfCircleWaveInit κ` is
$\kappa$-periodic. -/
theorem ghmTrajectory_halfCircleWave_periodic {κ : ℕ} (hκ : 5 ≤ κ) {t : ℕ} (ht : κ - 3 ≤ t) :
    ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) (t + κ) =
      ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) t := by
  ext i
  rw [ghmTrajectory_halfCircleWave_of_ge hκ (by omega) i,
    ghmTrajectory_halfCircleWave_of_ge hκ ht i]
  push_cast; rw [ZMod.natCast_self]; ring

/-- For every $\kappa \ge 5$ and every $t \in \mathbb{N}$, the trajectory from
`ghmHalfCircleWaveInit κ` on `cycleGraph κ` is not synchronized at time $t$. -/
theorem not_isSynchronized_ghmTrajectory_halfCircleWave {κ : ℕ} (hκ : 5 ≤ κ) (t : ℕ) :
    ¬ IsSynchronized (ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ) t) := by
  intro hsync
  rcases Nat.lt_or_ge t (κ - 3) with ht | ht
  · have h0 := hsync ⟨0, by omega⟩ ⟨κ - 1, by omega⟩
    rw [ghmTrajectory_halfCircleWave_of_le hκ ht.le ⟨0, by omega⟩,
      ghmTrajectory_halfCircleWave_of_le hκ ht.le ⟨κ - 1, by omega⟩] at h0
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ κ - 1 ≤ t + 1))] at h0
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega) h0
  · have h0 := hsync ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [ghmTrajectory_halfCircleWave_of_ge hκ ht ⟨0, by omega⟩,
      ghmTrajectory_halfCircleWave_of_ge hκ ht ⟨1, by omega⟩] at h0
    simp only [Nat.cast_zero, neg_zero, zero_add, Nat.cast_one] at h0
    have h10 : (1 : ZMod κ) = 0 := by
      have := congrArg (fun z ↦ z - ((t + 2 : ℕ) : ZMod κ)) h0
      simpa using this.symm
    exact one_ne_zero_zmod (by omega) h10

/-- For every $\kappa \ge 5$, the open-half-circle initial coloring `ghmHalfCircleWaveInit κ` on
`cycleGraph κ` never synchronizes. -/
theorem not_isEventuallySynchronized_ghmTrajectory_halfCircleWave {κ : ℕ} (hκ : 5 ≤ κ) :
    ¬ IsEventuallySynchronized (ghmTrajectory (cycleGraph κ) κ (ghmHalfCircleWaveInit κ)) :=
  fun ⟨S, hS⟩ ↦ not_isSynchronized_ghmTrajectory_halfCircleWave hκ S (hS S le_rfl)

/-- Concrete $5$-color failure of discrete half-circle synchronization on the connected cycle
graph $C_5$: `ghmHalfCircleWaveInit 5` is discrete half-circle concentrated yet rotates with
period $5$ from $t = 2$ onward without synchronizing. -/
theorem ghm_halfCircle_failure_five :
    (cycleGraph 5).Connected ∧
    IsDiscreteHalfCircle (ghmHalfCircleWaveInit 5) ∧
    (∀ t ≥ 2, ∀ i : Fin 5,
      ghmTrajectory (cycleGraph 5) 5 (ghmHalfCircleWaveInit 5) (t + 1) i =
        ghmTrajectory (cycleGraph 5) 5 (ghmHalfCircleWaveInit 5) t (i - 1)) ∧
    (∀ t ≥ 2,
      ghmTrajectory (cycleGraph 5) 5 (ghmHalfCircleWaveInit 5) (t + 5) =
        ghmTrajectory (cycleGraph 5) 5 (ghmHalfCircleWaveInit 5) t) ∧
    ¬ IsEventuallySynchronized (ghmTrajectory (cycleGraph 5) 5 (ghmHalfCircleWaveInit 5)) :=
  ⟨connected_cycleGraph_add_one, isDiscreteHalfCircle_ghmHalfCircleWaveInit le_rfl,
   fun _ ht i ↦ ghmTrajectory_halfCircleWave_succ_shift le_rfl ht i,
   fun _ ht ↦ ghmTrajectory_halfCircleWave_periodic le_rfl ht,
   not_isEventuallySynchronized_ghmTrajectory_halfCircleWave le_rfl⟩

end HalfCircleFailure

end Papers.arxiv_2012_14048
