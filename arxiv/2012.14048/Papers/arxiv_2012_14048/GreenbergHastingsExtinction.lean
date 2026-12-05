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

public import Papers.arxiv_2012_14048.GreenbergHastings

/-!
# Greenberg–Hastings Path and Acyclic Extinction, Complete Waves, and Cycle Waves

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Supplementary Information extinction lemma on paths and acyclic graphs, sharpness witnesses, and
non-synchronizing periodic traveling waves on complete and cycle graphs for the $\kappa$-color
Greenberg–Hastings model (GHM), from Bassi–Yim–Kodukula–Vendrow–Zhu–Lyu, *Learning to predict
synchronization of coupled oscillators on randomly generated graphs* (`arXiv:2012.14048v1`).

## Main declarations

- `Papers.arxiv_2012_14048.ghmTrajectory_eq_one_of_ne_zero`,
  `Papers.arxiv_2012_14048.ghmTrajectory_pred_of_eq_one`,
  `Papers.arxiv_2012_14048.exists_nonbacktracking_excitation_walk`,
  `Papers.arxiv_2012_14048.ghm_acyclic_extinguishes`,
  `Papers.arxiv_2012_14048.ghm_pathGraph_extinguishes_sharp`,
  `Papers.arxiv_2012_14048.ghm_pathGraph_extinguishes`,
  `Papers.arxiv_2012_14048.isEventuallySynchronized_ghmTrajectory_pathGraph`,
  `Papers.arxiv_2012_14048.ghm_pathGraph_thirty_five_extinguishes`,
  `Papers.arxiv_2012_14048.ghm_pathGraph_two_kappa_two_oscillates`,
  `Papers.arxiv_2012_14048.ghmPathImpulseInit`,
  `Papers.arxiv_2012_14048.ghmPathImpulseState`,
  `Papers.arxiv_2012_14048.ghmTrajectory_pathImpulseInit`,
  `Papers.arxiv_2012_14048.ghm_pathGraph_threshold_sharp`
- `Papers.arxiv_2012_14048.ghmTrajectory_top_of_surjective`,
  `Papers.arxiv_2012_14048.exists_not_eventuallySynchronized_ghm_top`,
  `Papers.arxiv_2012_14048.ghm_top_thirty_five_nonSync`,
  `Papers.arxiv_2012_14048.ghmCycleWaveInit`,
  `Papers.arxiv_2012_14048.ghmTrajectory_cycleWaveInit`,
  `Papers.arxiv_2012_14048.not_isEventuallySynchronized_ghmTrajectory_cycleWaveInit`,
  `Papers.arxiv_2012_14048.ghm_cycleGraph_thirty_five_nonSync`

## Source correspondence (`arXiv:2012.14048v1`)

- SI main Lemma on paths (`arxiv.tex`, lines 755–761): backtracking lemmas, acyclic generalization
  `ghm_acyclic_extinguishes`, path extinction `ghm_pathGraph_extinguishes_sharp` and
  `ghm_pathGraph_extinguishes`, $n = 30, \kappa = 5$ specialization
  `ghm_pathGraph_thirty_five_extinguishes`, and sharpness witnesses
  `ghm_pathGraph_two_kappa_two_oscillates` and `ghm_pathGraph_threshold_sharp`.
- Methods illustrative example (path vs. complete, `arxiv.tex`, line 276) and SI heading / Fig. 3
  caption discrepancy ("ring" vs. "path", `arxiv.tex`, lines 289 and 752): complete-graph waves
  `ghmTrajectory_top_of_surjective`, `exists_not_eventuallySynchronized_ghm_top`,
  `ghm_top_thirty_five_nonSync`, and cycle-graph waves `ghmTrajectory_cycleWaveInit`,
  `not_isEventuallySynchronized_ghmTrajectory_cycleWaveInit`, `ghm_cycleGraph_thirty_five_nonSync`.
-/

public section

namespace Papers.arxiv_2012_14048

open PaperLib.Dynamics SimpleGraph

/-! ### Auxiliary modular arithmetic and cycle-wave helpers -/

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

private lemma val_natCast_of_lt {κ m : ℕ} (hm : m < κ) : ((m : ZMod κ)).val = m := by
  have : NeZero κ := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm]

private lemma natCast_ne_zero_of_pos_lt {κ m : ℕ} (hpos : 0 < m) (hlt : m < κ) :
    (m : ZMod κ) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

private lemma fin_sub_one_cast_zmod {κ N : ℕ} (hκ : 2 ≤ κ) (hN : 1 ≤ N) (hdvd : κ ∣ N)
    (i : Fin N) :
    (((i - ⟨1 % N, Nat.mod_lt 1 (by omega)⟩).val : ℕ) : ZMod κ) = (i.val : ZMod κ) - 1 := by
  have hκN : κ ≤ N := Nat.le_of_dvd (by omega) hdvd
  let oneFin : Fin N := ⟨1 % N, Nat.mod_lt 1 (by omega)⟩
  have h1val : oneFin.val = 1 := by
    change 1 % N = 1
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hi0 : i.val = 0
  · have hlt : i < oneFin := by
      rw [Fin.lt_def, hi0, h1val]; omega
    have hsub : (i - oneFin).val = N - 1 := by
      rw [Fin.coe_sub_iff_lt.mpr hlt, hi0, h1val]; omega
    change (((i - oneFin).val : ℕ) : ZMod κ) = (i.val : ZMod κ) - 1
    rw [hsub, hi0, Nat.cast_zero, zero_sub]
    have hN0 : (N : ZMod κ) = 0 := (ZMod.natCast_eq_zero_iff N κ).mpr hdvd
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, hN0, zero_sub]
  · have hle : oneFin ≤ i := by
      rw [Fin.le_def, h1val]; omega
    have hsub : (i - oneFin).val = i.val - 1 := by
      rw [Fin.coe_sub_iff_le.mpr hle, h1val]
    change (((i - oneFin).val : ℕ) : ZMod κ) = (i.val : ZMod κ) - 1
    rw [hsub, Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]

private lemma cycleGraph_adj_sub_one_fin {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (cycleGraph N).Adj i (i - ⟨1 % N, Nat.mod_lt 1 (by omega)⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [cycleGraph_adj]; left
  have h1 : (⟨1 % (m + 2), Nat.mod_lt 1 (by omega)⟩ : Fin (m + 2)) = 1 := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
  rw [h1]; simp

private lemma ghmStep_cycleWave {κ N : ℕ} (hκ : 2 ≤ κ) (hN : 1 ≤ N) (hdvd : κ ∣ N)
    (c : ZMod κ) :
    ghmStep (cycleGraph N) κ (fun i : Fin N ↦ -(i.val : ZMod κ) + c) =
      fun i : Fin N ↦ -(i.val : ZMod κ) + (c + 1) := by
  have hκN : κ ≤ N := Nat.le_of_dvd (by omega) hdvd
  let oneFin : Fin N := ⟨1 % N, Nat.mod_lt 1 (by omega)⟩
  let f : Fin N → ZMod κ := fun j ↦ -(j.val : ZMod κ) + c
  ext i
  change ghmStep (cycleGraph N) κ f i = -(i.val : ZMod κ) + (c + 1)
  by_cases hi : -(i.val : ZMod κ) + c = 0
  · have hzero : f i = 0 := hi
    have hexc : ∃ u : Fin N, (cycleGraph N).Adj i u ∧ f u = 1 := by
      refine ⟨i - oneFin, cycleGraph_adj_sub_one_fin (by omega) i, ?_⟩
      change -(((i - oneFin).val : ℕ) : ZMod κ) + c = 1
      rw [fin_sub_one_cast_zmod hκ hN hdvd i]
      calc -((i.val : ZMod κ) - 1) + c = (-(i.val : ZMod κ) + c) + 1 := by ring
        _ = 1 := by rw [hi, zero_add]
    rw [ghmStep_of_zero_excited hzero hexc]
    calc (1 : ZMod κ) = 0 + 1 := (zero_add 1).symm
      _ = (-(i.val : ZMod κ) + c) + 1 := by rw [hi]
      _ = -(i.val : ZMod κ) + (c + 1) := by ring
  · have hnz : f i ≠ 0 := hi
    rw [ghmStep_of_ne_zero hnz]; dsimp only [f]; ring

/-! ### Section 1: Finite-Time Extinction on Paths and Acyclic Graphs, and Sharpness -/

section ExtinctionAndSharpness

private lemma ghmTrajectory_pred_val_of_two_le {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    (hκ : 2 ≤ κ) (X₀ : V → ZMod κ) {k : ℕ} {v : V}
    (h2 : 2 ≤ (ghmTrajectory G κ X₀ (k + 1) v).val) :
    (ghmTrajectory G κ X₀ k v).val = (ghmTrajectory G κ X₀ (k + 1) v).val - 1 := by
  have : NeZero κ := ⟨by omega⟩
  have hlt : (ghmTrajectory G κ X₀ (k + 1) v).val < κ := ZMod.val_lt _
  have hne : ghmTrajectory G κ X₀ k v ≠ 0 := by
    intro h0; rw [ghmTrajectory_succ] at h2
    by_cases hexc : ∃ u : V, G.Adj v u ∧ ghmTrajectory G κ X₀ k u = 1
    · rw [ghmStep_of_zero_excited h0 hexc] at h2
      have h1val : ((1 : ZMod κ)).val = 1 := by
        simpa using val_natCast_of_lt (by omega : 1 < κ)
      omega
    · have hno : ∀ u : V, G.Adj v u → ghmTrajectory G κ X₀ k u ≠ 1 :=
        fun u hadj hu ↦ hexc ⟨u, hadj, hu⟩
      rw [ghmStep_of_zero_not_excited h0 hno, ZMod.val_zero] at h2; omega
  have hsucc : ghmTrajectory G κ X₀ (k + 1) v = ghmTrajectory G κ X₀ k v + 1 := by
    rw [ghmTrajectory_succ, ghmStep_of_ne_zero hne]
  have hprev : ghmTrajectory G κ X₀ k v =
      (((ghmTrajectory G κ X₀ (k + 1) v).val - 1 : ℕ) : ZMod κ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ (ghmTrajectory G κ X₀ (k + 1) v).val),
      ZMod.natCast_zmod_val, Nat.cast_one, hsucc, add_sub_cancel_right]
  rw [hprev, val_natCast_of_lt (by omega)]

/-- Backtracking a refractory color to its most recent excitation: if $X_t(v) \neq 0$ and
$t \ge \mathrm{val}(X_t(v)) - 1$, then $X_{t - (\mathrm{val}(X_t(v)) - 1)}(v) = 1$. -/
theorem ghmTrajectory_eq_one_of_ne_zero {V : Type*} {G : SimpleGraph V} {κ : ℕ} (hκ : 2 ≤ κ)
    (X₀ : V → ZMod κ) {t : ℕ} {v : V}
    (hne : ghmTrajectory G κ X₀ t v ≠ 0)
    (ht : (ghmTrajectory G κ X₀ t v).val - 1 ≤ t) :
    ghmTrajectory G κ X₀ (t - ((ghmTrajectory G κ X₀ t v).val - 1)) v = 1 := by
  have : NeZero κ := ⟨by omega⟩
  have hpos : 1 ≤ (ghmTrajectory G κ X₀ t v).val := by
    have h0 : (ghmTrajectory G κ X₀ t v).val ≠ 0 :=
      fun hz ↦ hne ((ZMod.val_eq_zero _).mp hz)
    omega
  suffices haux : ∀ d t, (ghmTrajectory G κ X₀ t v).val = d + 1 → d ≤ t →
      ghmTrajectory G κ X₀ (t - d) v = 1 from
    haux ((ghmTrajectory G κ X₀ t v).val - 1) t (by omega) ht
  intro d; induction d with
  | zero =>
    intro s hs _
    have hcast : ghmTrajectory G κ X₀ s v = (((ghmTrajectory G κ X₀ s v).val : ℕ) : ZMod κ) :=
      (ZMod.natCast_zmod_val _).symm
    rw [Nat.sub_zero, hcast, hs]; simp
  | succ d ih =>
    intro s hs hds
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have h2 : 2 ≤ (ghmTrajectory G κ X₀ (k + 1) v).val := by omega
    have hpred : (ghmTrajectory G κ X₀ k v).val = d + 1 := by
      rw [ghmTrajectory_pred_val_of_two_le hκ X₀ h2, hs]; omega
    rw [show k + 1 - (d + 1) = k - d by omega]
    exact ih k hpred (by omega)

/-- An excited state $X_{k + 1}(w) = 1$ ($\kappa \ge 2$) necessarily came from a rested vertex
$X_k(w) = 0$ adjacent to an excited vertex $X_k(u) = 1$. -/
theorem ghmTrajectory_pred_of_eq_one {V : Type*} {G : SimpleGraph V} {κ : ℕ} (hκ : 2 ≤ κ)
    (X₀ : V → ZMod κ) {k : ℕ} {w : V} (h1 : ghmTrajectory G κ X₀ (k + 1) w = 1) :
    ghmTrajectory G κ X₀ k w = 0 ∧
      ∃ u : V, G.Adj w u ∧ ghmTrajectory G κ X₀ k u = 1 := by
  have hw0 : ghmTrajectory G κ X₀ k w = 0 := by
    by_contra hne
    rw [ghmTrajectory_succ, ghmStep_of_ne_zero hne] at h1
    exact hne (add_right_cancel (by simpa using h1 : ghmTrajectory G κ X₀ k w + 1 = 0 + 1))
  refine ⟨hw0, ?_⟩; by_contra hno
  have hall : ∀ u : V, G.Adj w u → ghmTrajectory G κ X₀ k u ≠ 1 :=
    fun u hadj hu ↦ hno ⟨u, hadj, hu⟩
  rw [ghmTrajectory_succ, ghmStep_of_zero_not_excited hw0 hall] at h1
  exact one_ne_zero_zmod hκ h1.symm

/-- Any excited state $X_s(v) = 1$ under $\kappa \ge 3$ Greenberg–Hastings dynamics can be
backtracked along a non-backtracking walk of length $s$ whose vertices are excited at each
consecutive step. -/
theorem exists_nonbacktracking_excitation_walk {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    (hκ : 3 ≤ κ) (X₀ : V → ZMod κ) {s : ℕ} {v : V} (h1 : ghmTrajectory G κ X₀ s v = 1) :
    ∃ w : Fin (s + 1) → V,
      w ⟨s, Nat.lt_succ_self s⟩ = v ∧
      (∀ k : Fin s, G.Adj (w k.castSucc) (w k.succ)) ∧
      (∀ k : Fin (s + 1), ghmTrajectory G κ X₀ k.val (w k) = 1) ∧
      (∀ k : Fin s, ghmTrajectory G κ X₀ k.val (w k.succ) = 0) ∧
      (∀ (k : ℕ) (hk : k + 2 ≤ s),
        w ⟨k + 2, by omega⟩ ≠ w ⟨k, by omega⟩) := by
  suffices hbase : ∀ (s : ℕ) (v : V), ghmTrajectory G κ X₀ s v = 1 →
      ∃ w : Fin (s + 1) → V,
        w ⟨s, Nat.lt_succ_self s⟩ = v ∧
        (∀ k : Fin s, G.Adj (w k.castSucc) (w k.succ)) ∧
        (∀ k : Fin (s + 1), ghmTrajectory G κ X₀ k.val (w k) = 1) ∧
        (∀ k : Fin s, ghmTrajectory G κ X₀ k.val (w k.succ) = 0) by
    obtain ⟨w, hend, hadj, hone, hzero⟩ := hbase s v h1
    refine ⟨w, hend, hadj, hone, hzero, fun k hk hback ↦ ?_⟩
    have hk1 : ghmTrajectory G κ X₀ k (w ⟨k, by omega⟩) = 1 := hone ⟨k, by omega⟩
    have hk2 : ghmTrajectory G κ X₀ (k + 1) (w ⟨k, by omega⟩) = 2 := by
      rw [ghmTrajectory_succ,
        ghmStep_of_ne_zero (by rw [hk1]; exact one_ne_zero_zmod (by omega)), hk1]
      norm_num
    have hk0 : ghmTrajectory G κ X₀ (k + 1) (w ⟨k + 2, by omega⟩) = 0 :=
      hzero ⟨k + 1, by omega⟩
    rw [hback, hk2] at hk0
    exact two_ne_zero_zmod hκ hk0
  intro s; induction s with
  | zero =>
    intro v hv
    refine ⟨fun _ ↦ v, rfl, fun k ↦ Fin.elim0 k, fun k ↦ ?_, fun k ↦ Fin.elim0 k⟩
    rw [show k.val = 0 by omega]; exact hv
  | succ s ih =>
    intro v hv
    obtain ⟨hv0, u, hadj_vu, hu1⟩ := ghmTrajectory_pred_of_eq_one (by omega) X₀ hv
    obtain ⟨w', hw'_end, hw'_adj, hw'_one, hw'_zero⟩ := ih u hu1
    let w : Fin (s + 2) → V := fun i ↦ if h : i.val ≤ s then w' ⟨i.val, by omega⟩ else v
    refine ⟨w, by simp [w], fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hks : k.val < s
      · simpa [w, show k.val ≤ s by omega, show k.val + 1 ≤ s by omega] using
          hw'_adj ⟨k.val, hks⟩
      · have hkeq : k.val = s := by omega
        simp only [w, Fin.val_castSucc, Fin.val_succ, show k.val ≤ s by omega,
          show ¬ k.val + 1 ≤ s by omega, ↓reduceDIte]
        rw [show (⟨k.val, by omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ from Fin.ext hkeq,
          hw'_end]
        exact hadj_vu.symm
    · by_cases hks : k.val ≤ s
      · simpa [w, hks] using hw'_one ⟨k.val, by omega⟩
      · have hkeq : k.val = s + 1 := by omega
        have hwnot : w k = v := by simp [w, hks]
        rw [hwnot, hkeq]; exact hv
    · by_cases hks : k.val < s
      · simpa [w, show k.val + 1 ≤ s by omega] using hw'_zero ⟨k.val, hks⟩
      · have hkeq : k.val = s := by omega
        have hwnot : w k.succ = v := by simp [w, show ¬ k.val + 1 ≤ s by omega]
        rw [hwnot, hkeq]; exact hv0

private def walkOfSeq {V : Type*} {G : SimpleGraph V} :
    ∀ (s : ℕ) (w : Fin (s + 1) → V),
      (∀ k : Fin s, G.Adj (w k.castSucc) (w k.succ)) →
      G.Walk (w 0) (w (Fin.last s))
  | 0, _, _ => Walk.nil
  | s + 1, w, hadj =>
    Walk.cons (hadj 0) (walkOfSeq s (fun i ↦ w i.succ) (fun k ↦ hadj k.succ))

private lemma walkOfSeq_length {V : Type*} {G : SimpleGraph V} :
    ∀ (s : ℕ) (w : Fin (s + 1) → V)
      (hadj : ∀ k : Fin s, G.Adj (w k.castSucc) (w k.succ)),
      (walkOfSeq s w hadj).length = s
  | 0, _, _ => rfl
  | s + 1, w, hadj => by
    change (Walk.cons (hadj 0) (walkOfSeq s (fun i ↦ w i.succ) (fun k ↦ hadj k.succ))).length =
      s + 1
    rw [Walk.length_cons, walkOfSeq_length s]

private lemma walkOfSeq_edges_isChain {V : Type*} {G : SimpleGraph V} :
    ∀ (s : ℕ) (w : Fin (s + 1) → V)
      (hadj : ∀ k : Fin s, G.Adj (w k.castSucc) (w k.succ))
      (_hnb : ∀ (k : ℕ) (hk : k + 2 ≤ s),
        w ⟨k + 2, by omega⟩ ≠ w ⟨k, by omega⟩),
      List.IsChain (· ≠ ·) (walkOfSeq s w hadj).edges
  | 0, _, _, _ => List.isChain_nil
  | 1, _, _, _ => List.isChain_singleton _
  | s + 2, w, hadj, hnb => by
    have hrest := walkOfSeq_edges_isChain (s + 1) (fun i ↦ w i.succ)
      (fun k ↦ hadj k.succ) (fun k hk ↦ hnb (k + 1) (by omega))
    have hed1 : (walkOfSeq (s + 2) w hadj).edges =
        s(w (Fin.castSucc 0), w (Fin.succ 0)) ::
          (walkOfSeq (s + 1) (fun i ↦ w i.succ) (fun k ↦ hadj k.succ)).edges := rfl
    have hed2 : (walkOfSeq (s + 1) (fun i ↦ w i.succ) (fun k ↦ hadj k.succ)).edges =
        s(w (Fin.succ (Fin.castSucc 0)), w (Fin.succ (Fin.succ 0))) ::
          (walkOfSeq s (fun i ↦ w i.succ.succ) (fun k ↦ hadj k.succ.succ)).edges := rfl
    rw [hed1]; rw [hed2] at hrest ⊢
    refine List.isChain_cons_cons.mpr ⟨fun heq ↦ ?_, hrest⟩
    rcases Sym2.eq_iff.mp heq with ⟨h01, _⟩ | ⟨h02, _⟩
    · exact (hadj 0).ne h01
    · exact hnb 0 (by omega) h02.symm

/-- Universal finite-time extinction on finite acyclic graphs: for $\kappa \ge 3$ and any finite
acyclic simple graph $G$ on $n = |V| \ge 1$ vertices, every Greenberg–Hastings trajectory vanishes
for all $t \ge |V| + \kappa - 2$. -/
theorem ghm_acyclic_extinguishes {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {κ : ℕ} (hκ : 3 ≤ κ) (hn : 1 ≤ Fintype.card V)
    (X₀ : V → ZMod κ) {t : ℕ} (ht : Fintype.card V + κ - 2 ≤ t) :
    ghmTrajectory G κ X₀ t = 0 := by
  ext v; by_contra hne
  have : NeZero κ := ⟨by omega⟩
  have hlt : (ghmTrajectory G κ X₀ t v).val < κ := ZMod.val_lt _
  have h1 : ghmTrajectory G κ X₀ (t - ((ghmTrajectory G κ X₀ t v).val - 1)) v = 1 :=
    ghmTrajectory_eq_one_of_ne_zero (by omega) X₀ hne (by omega)
  set s := t - ((ghmTrajectory G κ X₀ t v).val - 1)
  have hs_ge : Fintype.card V ≤ s := by omega
  obtain ⟨w, _, hadj, _, _, hnb⟩ := exists_nonbacktracking_excitation_walk hκ X₀ h1
  let p := walkOfSeq s w hadj
  have hp : p.IsPath := (hacyc.isPath_iff_isChain p).mpr (walkOfSeq_edges_isChain s w hadj hnb)
  have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  rw [p.length_support, walkOfSeq_length] at hcard; omega

/-- Sharp finite-time extinction on path graphs: for $\kappa \ge 3$ and $n \ge 1$, every
Greenberg–Hastings trajectory on `pathGraph n` vanishes for all $t \ge n + \kappa - 2$. -/
theorem ghm_pathGraph_extinguishes_sharp {κ n : ℕ} (hκ : 3 ≤ κ) (hn : 1 ≤ n)
    (X₀ : Fin n → ZMod κ) {t : ℕ} (ht : n + κ - 2 ≤ t) :
    ghmTrajectory (pathGraph n) κ X₀ t = 0 :=
  ghm_acyclic_extinguishes (isAcyclic_pathGraph n) hκ (by simpa using hn) X₀ (by simpa using ht)

/-- Universal finite-time extinction on path graphs at and after iteration $n + \kappa$: for
$\kappa \ge 3$ and $n \ge 1$, every Greenberg–Hastings trajectory on `pathGraph n` vanishes for
all $t \ge n + \kappa$. -/
theorem ghm_pathGraph_extinguishes {κ n : ℕ} (hκ : 3 ≤ κ) (hn : 1 ≤ n)
    (X₀ : Fin n → ZMod κ) {t : ℕ} (ht : n + κ ≤ t) :
    ghmTrajectory (pathGraph n) κ X₀ t = 0 :=
  ghm_pathGraph_extinguishes_sharp hκ hn X₀ (by omega)

/-- Every Greenberg–Hastings trajectory with $\kappa \ge 3$ on `pathGraph n` ($n \ge 1$) is
eventually synchronized. -/
theorem isEventuallySynchronized_ghmTrajectory_pathGraph {κ n : ℕ} (hκ : 3 ≤ κ) (hn : 1 ≤ n)
    (X₀ : Fin n → ZMod κ) :
    IsEventuallySynchronized (ghmTrajectory (pathGraph n) κ X₀) :=
  (isEventuallySynchronized_ghmTrajectory_iff_eventually_zero (pathGraph n) (by omega) X₀).mpr
    ⟨n + κ - 2, fun _ ht ↦ ghm_pathGraph_extinguishes_sharp hκ hn X₀ ht⟩

/-- Concrete $30$-node path specialization with $\kappa = 5$: every trajectory extinguishes by
iteration $33$ (and in particular at and after iteration $35 = 30 + 5$) and eventually
synchronizes. -/
theorem ghm_pathGraph_thirty_five_extinguishes (X₀ : Fin 30 → ZMod 5) :
    (∀ t ≥ 35, ghmTrajectory (pathGraph 30) 5 X₀ t = 0) ∧
    IsEventuallySynchronized (ghmTrajectory (pathGraph 30) 5 X₀) :=
  ⟨fun _ ht ↦ ghm_pathGraph_extinguishes (by omega) (by omega) X₀ ht,
   isEventuallySynchronized_ghmTrajectory_pathGraph (by omega) (by omega) X₀⟩

/-- Sharpness of $\kappa \ge 3$: at $\kappa = 2$ on `pathGraph 2`, the initial configuration
$(1, 0)$ alternates periodically between $(1, 0)$ and $(0, 1)$ and never synchronizes. -/
theorem ghm_pathGraph_two_kappa_two_oscillates :
    (∀ m : ℕ, ghmTrajectory (pathGraph 2) 2 (![(1 : ZMod 2), 0]) (2 * m) = ![1, 0]) ∧
    (∀ m : ℕ, ghmTrajectory (pathGraph 2) 2 (![(1 : ZMod 2), 0]) (2 * m + 1) = ![0, 1]) ∧
    ¬ IsEventuallySynchronized (ghmTrajectory (pathGraph 2) 2 (![(1 : ZMod 2), 0])) := by
  have h10 : ghmStep (pathGraph 2) 2 (![(1 : ZMod 2), 0]) = ![0, 1] := by
    ext i; fin_cases i
    · rw [ghmStep_of_ne_zero (by decide)]; decide
    · have hv : ![(1 : ZMod 2), 0] 1 = 0 := rfl
      have hex : ∃ u : Fin 2, (pathGraph 2).Adj 1 u ∧ ![(1 : ZMod 2), 0] u = 1 :=
        ⟨0, by rw [pathGraph_adj]; right; rfl, rfl⟩
      exact (ghmStep_of_zero_excited hv hex).trans (by decide)
  have h01 : ghmStep (pathGraph 2) 2 (![(0 : ZMod 2), 1]) = ![1, 0] := by
    ext i; fin_cases i
    · have hv : ![(0 : ZMod 2), 1] 0 = 0 := rfl
      have hex : ∃ u : Fin 2, (pathGraph 2).Adj 0 u ∧ ![(0 : ZMod 2), 1] u = 1 :=
        ⟨1, by rw [pathGraph_adj]; left; rfl, rfl⟩
      exact (ghmStep_of_zero_excited hv hex).trans (by decide)
    · rw [ghmStep_of_ne_zero (by decide)]; decide
  have heven : ∀ m : ℕ,
      ghmTrajectory (pathGraph 2) 2 (![(1 : ZMod 2), 0]) (2 * m) = ![1, 0] := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, ghmTrajectory_succ,
        ghmTrajectory_succ, ih, h10, h01]
  have hodd : ∀ m : ℕ,
      ghmTrajectory (pathGraph 2) 2 (![(1 : ZMod 2), 0]) (2 * m + 1) = ![0, 1] :=
    fun m ↦ by rw [ghmTrajectory_succ, heven m, h10]
  refine ⟨heven, hodd, fun ⟨S, hS⟩ ↦ ?_⟩
  have hsync := hS (2 * S) (by omega)
  rw [heven S] at hsync; exact absurd (hsync 0 1) (by decide)

/-- Endpoint impulse initial coloring on `pathGraph n`: vertex $0$ is excited ($1$) and all
other vertices are rested ($0$). -/
def ghmPathImpulseInit (κ n : ℕ) (i : Fin n) : ZMod κ :=
  if i.val = 0 then 1 else 0

/-- Closed-form propagating pulse state at time $t$ from `ghmPathImpulseInit κ n`. -/
def ghmPathImpulseState (κ n t : ℕ) (i : Fin n) : ZMod κ :=
  if i.val ≤ t ∧ t ≤ i.val + κ - 2 then ((t - i.val + 1 : ℕ) : ZMod κ) else 0

/-- Pointwise definitional unfolding of `ghmPathImpulseState`. -/
theorem ghmPathImpulseState_def (κ n t : ℕ) (i : Fin n) :
    ghmPathImpulseState κ n t i =
      if i.val ≤ t ∧ t ≤ i.val + κ - 2 then ((t - i.val + 1 : ℕ) : ZMod κ) else 0 := by rfl

/-- Exact trajectory formula for the endpoint impulse coloring `ghmPathImpulseInit κ n` on
`pathGraph n` when $\kappa \ge 3$. -/
theorem ghmTrajectory_pathImpulseInit {κ n : ℕ} (hκ : 3 ≤ κ) (t : ℕ) :
    ghmTrajectory (pathGraph n) κ (ghmPathImpulseInit κ n) t = ghmPathImpulseState κ n t := by
  induction t with
  | zero =>
    ext i; rw [ghmTrajectory_zero, ghmPathImpulseInit, ghmPathImpulseState]
    by_cases h0 : i.val = 0
    · simp [h0]
    · have hnot : ¬ (i.val ≤ 0 ∧ 0 ≤ i.val + κ - 2) := by omega
      simp [h0]
  | succ t ih =>
    rw [ghmTrajectory_succ, ih]
    have h1_iff : ∀ u : Fin n, ghmPathImpulseState κ n t u = 1 ↔ u.val = t := by
      intro u; rw [ghmPathImpulseState]; constructor
      · intro hu; split_ifs at hu with hrange
        · have hval := congrArg ZMod.val hu
          rw [val_natCast_of_lt (by omega : t - u.val + 1 < κ),
            show ((1 : ZMod κ)).val = 1 by
              simpa using val_natCast_of_lt (by omega : 1 < κ)] at hval
          omega
        · exact absurd hu.symm (one_ne_zero_zmod (by omega))
      · intro hu; have hrange : u.val ≤ t ∧ t ≤ u.val + κ - 2 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrange h), hu, Nat.sub_self, zero_add,
          Nat.cast_one]
    ext i
    by_cases hmid : i.val ≤ t ∧ t ≤ i.val + κ - 3
    · have hrange : i.val ≤ t ∧ t ≤ i.val + κ - 2 := by omega
      have hne : ghmPathImpulseState κ n t i ≠ 0 := by
        rw [ghmPathImpulseState, ite_eq_left_iff.mpr (fun h ↦ absurd hrange h)]
        exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
      rw [ghmStep_of_ne_zero hne, ghmPathImpulseState,
        ite_eq_left_iff.mpr (fun h ↦ absurd hrange h), ghmPathImpulseState,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.val ≤ t + 1 ∧ t + 1 ≤ i.val + κ - 2) h),
        show t + 1 - i.val + 1 = (t - i.val + 1) + 1 by omega]
      push_cast; ring
    · by_cases htop : t = i.val + κ - 2
      · have hrange : i.val ≤ t ∧ t ≤ i.val + κ - 2 := by omega
        have hne : ghmPathImpulseState κ n t i ≠ 0 := by
          rw [ghmPathImpulseState, ite_eq_left_iff.mpr (fun h ↦ absurd hrange h)]
          exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
        rw [ghmStep_of_ne_zero hne, ghmPathImpulseState,
          ite_eq_left_iff.mpr (fun h ↦ absurd hrange h), ghmPathImpulseState,
          ite_eq_right_iff.mpr (fun h ↦ absurd h
            (by omega : ¬ (i.val ≤ t + 1 ∧ t + 1 ≤ i.val + κ - 2)))]
        calc (((t - i.val + 1 : ℕ) : ZMod κ) + 1)
            = (((t - i.val + 1 + 1 : ℕ) : ZMod κ)) := by push_cast; ring
          _ = (κ : ZMod κ) := by rw [show t - i.val + 1 + 1 = κ by omega]
          _ = 0 := ZMod.natCast_self κ
      · by_cases hfront : t + 1 = i.val
        · have hi0 : ghmPathImpulseState κ n t i = 0 :=
            by rw [ghmPathImpulseState, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          have hexc : ∃ u : Fin n, (pathGraph n).Adj i u ∧ ghmPathImpulseState κ n t u = 1 :=
            ⟨⟨t, by omega⟩, by rw [pathGraph_adj]; right; exact hfront,
              (h1_iff ⟨t, by omega⟩).mpr rfl⟩
          rw [ghmStep_of_zero_excited hi0 hexc, ghmPathImpulseState,
            ite_eq_left_iff.mpr (fun h ↦ absurd
              (by omega : i.val ≤ t + 1 ∧ t + 1 ≤ i.val + κ - 2) h),
            show t + 1 - i.val + 1 = 1 by omega, Nat.cast_one]
        · have hi0 : ghmPathImpulseState κ n t i = 0 :=
            by rw [ghmPathImpulseState, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          rw [ghmStep_of_zero_not_excited hi0, ghmPathImpulseState,
            ite_eq_right_iff.mpr (fun h ↦ absurd h
              (by omega : ¬ (i.val ≤ t + 1 ∧ t + 1 ≤ i.val + κ - 2)))]
          intro u hadj hu1
          have huval : u.val = t := (h1_iff u).mp hu1
          rw [pathGraph_adj] at hadj; omega

/-- Sharpness of the extinction time $n + \kappa - 2$ on `pathGraph n`: for every $\kappa \ge 3$
and $n \ge 1$, the endpoint impulse has color $-1 \neq 0$ at vertex $n - 1$ at time
$n + \kappa - 3$, and for $n \ge 2$ is not synchronized at time $n + \kappa - 3$. -/
theorem ghm_pathGraph_threshold_sharp {κ n : ℕ} (hκ : 3 ≤ κ) (hn : 1 ≤ n) :
    ghmTrajectory (pathGraph n) κ (ghmPathImpulseInit κ n) (n + κ - 3) ⟨n - 1, by omega⟩ = -1 ∧
    ghmTrajectory (pathGraph n) κ (ghmPathImpulseInit κ n) (n + κ - 3) ⟨n - 1, by omega⟩ ≠ 0 ∧
    (2 ≤ n → ¬ IsSynchronized
      (ghmTrajectory (pathGraph n) κ (ghmPathImpulseInit κ n) (n + κ - 3))) := by
  have hval : ghmTrajectory (pathGraph n) κ (ghmPathImpulseInit κ n)
      (n + κ - 3) ⟨n - 1, by omega⟩ = -1 := by
    rw [ghmTrajectory_pathImpulseInit hκ, ghmPathImpulseState,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simp; omega) h),
      show n + κ - 3 - (n - 1) + 1 = κ - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ κ), ZMod.natCast_self, Nat.cast_one, zero_sub]
  refine ⟨hval, by rw [hval]; exact neg_one_ne_zero_zmod (by omega), fun hn2 hsync ↦ ?_⟩
  have hprev : ghmTrajectory (pathGraph n) κ (ghmPathImpulseInit κ n)
      (n + κ - 3) ⟨n - 2, by omega⟩ = 0 := by
    rw [ghmTrajectory_pathImpulseInit hκ, ghmPathImpulseState,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp; omega))]
  have heq := hsync ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
  rw [hval, hprev] at heq; exact neg_one_ne_zero_zmod (by omega) heq

end ExtinctionAndSharpness

/-! ### Section 2: Non-Synchronizing Periodic Waves on Complete Graphs and Cycles -/

section CompleteAndCycleWaves

/-- On the complete graph `(⊤ : SimpleGraph V)` with $\kappa \ge 2$, any configuration containing
at least one excited vertex advances uniformly by $+1 \bmod \kappa$ at every vertex. -/
theorem ghmStep_top_of_exists_one {V : Type*} {κ : ℕ} (hκ : 2 ≤ κ) {X : V → ZMod κ}
    (hex : ∃ u : V, X u = 1) :
    ghmStep (⊤ : SimpleGraph V) κ X = fun v ↦ X v + 1 := by
  ext v; by_cases hv : X v = 0
  · obtain ⟨u, hu⟩ := hex
    have hvu : v ≠ u := fun heq ↦ one_ne_zero_zmod hκ (by rw [← hu, ← heq, hv])
    rw [ghmStep_of_zero_excited hv ⟨u, hvu, hu⟩, hv, zero_add]
  · exact ghmStep_of_ne_zero hv

/-- On the complete graph `(⊤ : SimpleGraph V)` with $\kappa \ge 3$, every surjective initial
coloring $X_0 : V \to \mathrm{ZMod}(\kappa)$ evolves uniformly by $+t \bmod \kappa$. -/
theorem ghmTrajectory_top_of_surjective {V : Type*} {κ : ℕ} (hκ : 3 ≤ κ) {X₀ : V → ZMod κ}
    (hsurj : Function.Surjective X₀) (t : ℕ) (v : V) :
    ghmTrajectory (⊤ : SimpleGraph V) κ X₀ t v = X₀ v + (t : ZMod κ) := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    have hfun : ghmTrajectory (⊤ : SimpleGraph V) κ X₀ t = fun u ↦ X₀ u + (t : ZMod κ) :=
      funext ih
    obtain ⟨u, hu⟩ := hsurj (1 - (t : ZMod κ))
    have hex : ∃ u : V, ghmTrajectory (⊤ : SimpleGraph V) κ X₀ t u = 1 :=
      ⟨u, by rw [hfun]; simp [hu]⟩
    rw [ghmTrajectory_succ, ghmStep_top_of_exists_one (by omega) hex, hfun]; push_cast; ring

/-- On the complete graph `(⊤ : SimpleGraph V)` with $\kappa \ge 3$, every surjective initial
coloring generates a $\kappa$-periodic trajectory. -/
theorem ghmTrajectory_top_periodic_of_surjective {V : Type*} {κ : ℕ} (hκ : 3 ≤ κ)
    {X₀ : V → ZMod κ} (hsurj : Function.Surjective X₀) (t : ℕ) :
    ghmTrajectory (⊤ : SimpleGraph V) κ X₀ (t + κ) = ghmTrajectory (⊤ : SimpleGraph V) κ X₀ t := by
  ext v
  rw [ghmTrajectory_top_of_surjective hκ hsurj (t + κ) v,
    ghmTrajectory_top_of_surjective hκ hsurj t v, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- On the complete graph `(⊤ : SimpleGraph V)` with $\kappa \ge 3$, a trajectory starting from a
surjective initial coloring is never synchronized. -/
theorem not_isEventuallySynchronized_ghmTrajectory_top_of_surjective {V : Type*} {κ : ℕ}
    (hκ : 3 ≤ κ) {X₀ : V → ZMod κ} (hsurj : Function.Surjective X₀) :
    ¬ IsEventuallySynchronized (ghmTrajectory (⊤ : SimpleGraph V) κ X₀) := by
  rintro ⟨S, hS⟩; obtain ⟨u₀, hu₀⟩ := hsurj 0; obtain ⟨u₁, hu₁⟩ := hsurj 1
  have hsync := hS S le_rfl u₀ u₁
  rw [ghmTrajectory_top_of_surjective hκ hsurj S u₀,
    ghmTrajectory_top_of_surjective hκ hsurj S u₁, hu₀, hu₁] at hsync
  exact one_ne_zero_zmod (by omega) (add_right_cancel hsync).symm

/-- On any finite complete graph with $|V| \ge \kappa \ge 3$, there exists a $\kappa$-periodic
non-synchronizing Greenberg–Hastings trajectory. -/
theorem exists_not_eventuallySynchronized_ghm_top {V : Type*} [Fintype V] {κ : ℕ} (hκ : 3 ≤ κ)
    (hcard : κ ≤ Fintype.card V) :
    ∃ X₀ : V → ZMod κ,
      (∀ t : ℕ,
        ghmTrajectory (⊤ : SimpleGraph V) κ X₀ (t + κ) =
          ghmTrajectory (⊤ : SimpleGraph V) κ X₀ t) ∧
      ¬ IsEventuallySynchronized (ghmTrajectory (⊤ : SimpleGraph V) κ X₀) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let X₀ : V → ZMod κ := fun v ↦ ((e v).val : ZMod κ)
  have hsurj : Function.Surjective X₀ := fun z ↦ by
    have : NeZero κ := ⟨by omega⟩
    exact ⟨e.symm ⟨z.val, lt_of_lt_of_le (ZMod.val_lt z) hcard⟩, by simp [X₀]⟩
  exact ⟨X₀, ghmTrajectory_top_periodic_of_surjective hκ hsurj,
    not_isEventuallySynchronized_ghmTrajectory_top_of_surjective hκ hsurj⟩

/-- Concrete $30$-node complete-graph specialization with $\kappa = 5$: the coloring
$i \mapsto i \bmod 5$ yields a $5$-periodic non-synchronizing trajectory on $K_{30}$. -/
theorem ghm_top_thirty_five_nonSync :
    (⊤ : SimpleGraph (Fin 30)).Connected ∧
    (∀ t : ℕ,
      ghmTrajectory (⊤ : SimpleGraph (Fin 30)) 5 (fun i : Fin 30 ↦ (i.val : ZMod 5)) (t + 5) =
        ghmTrajectory (⊤ : SimpleGraph (Fin 30)) 5 (fun i : Fin 30 ↦ (i.val : ZMod 5)) t) ∧
    ¬ IsEventuallySynchronized
      (ghmTrajectory (⊤ : SimpleGraph (Fin 30)) 5 (fun i : Fin 30 ↦ (i.val : ZMod 5))) := by
  have hsurj : Function.Surjective (fun i : Fin 30 ↦ (i.val : ZMod 5)) := fun z ↦
    ⟨⟨z.val, lt_trans (ZMod.val_lt z) (by omega)⟩, ZMod.natCast_zmod_val z⟩
  exact ⟨SimpleGraph.connected_top, ghmTrajectory_top_periodic_of_surjective (by omega) hsurj,
    not_isEventuallySynchronized_ghmTrajectory_top_of_surjective (by omega) hsurj⟩

/-- Initial rotating-wave coloring $i \mapsto -i \bmod \kappa$ on `cycleGraph N`. -/
def ghmCycleWaveInit (κ N : ℕ) (i : Fin N) : ZMod κ := -(i.val : ZMod κ)

/-- Definitional unfolding of `ghmCycleWaveInit`. -/
theorem ghmCycleWaveInit_def (κ N : ℕ) (i : Fin N) :
    ghmCycleWaveInit κ N i = -(i.val : ZMod κ) := by rfl

/-- Exact trajectory formula for `ghmCycleWaveInit κ N` on `cycleGraph N` whenever $\kappa \ge 3$,
$N \ge 1$, and $\kappa \mid N$: every vertex shifts uniformly by $+t \bmod \kappa$. -/
theorem ghmTrajectory_cycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N) (hdvd : κ ∣ N)
    (t : ℕ) (i : Fin N) :
    ghmTrajectory (cycleGraph N) κ (ghmCycleWaveInit κ N) t i =
      -((i.val : ZMod κ) - (t : ZMod κ)) := by
  suffices hfun : ∀ t : ℕ,
      ghmTrajectory (cycleGraph N) κ (ghmCycleWaveInit κ N) t =
        fun j : Fin N ↦ -(j.val : ZMod κ) + (t : ZMod κ) by
    rw [hfun t]; ring
  intro t; induction t with
  | zero => ext j; simp [ghmCycleWaveInit_def]
  | succ t ih =>
    rw [ghmTrajectory_succ, ih, ghmStep_cycleWave (by omega) hN hdvd (t : ZMod κ)]
    ext j; push_cast; rfl

/-- For $\kappa \ge 3$, $N \ge 1$, and $\kappa \mid N$, `ghmCycleWaveInit κ N` generates a
$\kappa$-periodic trajectory on `cycleGraph N`. -/
theorem ghmTrajectory_cycleWaveInit_periodic {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N) (hdvd : κ ∣ N)
    (t : ℕ) :
    ghmTrajectory (cycleGraph N) κ (ghmCycleWaveInit κ N) (t + κ) =
      ghmTrajectory (cycleGraph N) κ (ghmCycleWaveInit κ N) t := by
  ext i
  rw [ghmTrajectory_cycleWaveInit hκ hN hdvd (t + κ) i,
    ghmTrajectory_cycleWaveInit hκ hN hdvd t i, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- For $\kappa \ge 3$, $N \ge 1$, and $\kappa \mid N$, the traveling wave from
`ghmCycleWaveInit κ N` on `cycleGraph N` is never synchronized at any time $t$. -/
theorem not_isSynchronized_ghmTrajectory_cycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ ∣ N) (t : ℕ) :
    ¬ IsSynchronized (ghmTrajectory (cycleGraph N) κ (ghmCycleWaveInit κ N) t) := by
  have hκN : κ ≤ N := Nat.le_of_dvd (by omega) hdvd
  intro hsync
  have h01 := hsync ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [ghmTrajectory_cycleWaveInit hκ hN hdvd t ⟨0, by omega⟩,
    ghmTrajectory_cycleWaveInit hκ hN hdvd t ⟨1, by omega⟩] at h01
  simp only [Nat.cast_zero, zero_sub, neg_neg, Nat.cast_one] at h01
  have h10 : (1 : ZMod κ) = 0 := by
    have := congrArg (fun z ↦ (t : ZMod κ) - z) h01
    simpa [sub_sub_cancel] using this.symm
  exact one_ne_zero_zmod (by omega) h10

/-- For $\kappa \ge 3$, $N \ge 1$, and $\kappa \mid N$, the traveling wave from
`ghmCycleWaveInit κ N` on `cycleGraph N` does not eventually synchronize. -/
theorem not_isEventuallySynchronized_ghmTrajectory_cycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ)
    (hN : 1 ≤ N) (hdvd : κ ∣ N) :
    ¬ IsEventuallySynchronized (ghmTrajectory (cycleGraph N) κ (ghmCycleWaveInit κ N)) :=
  fun ⟨S, hS⟩ ↦ not_isSynchronized_ghmTrajectory_cycleWaveInit hκ hN hdvd S (hS S le_rfl)

/-- Concrete $30$-node cycle witness with $\kappa = 5$: on the connected ring `cycleGraph 30`,
`ghmCycleWaveInit 5 30` rotates with period $5$, is nonzero at time $35 = 30 + 5$, and never
synchronizes. -/
theorem ghm_cycleGraph_thirty_five_nonSync :
    (cycleGraph 30).Connected ∧
    (∀ t : ℕ,
      ghmTrajectory (cycleGraph 30) 5 (ghmCycleWaveInit 5 30) (t + 5) =
        ghmTrajectory (cycleGraph 30) 5 (ghmCycleWaveInit 5 30) t) ∧
    ghmTrajectory (cycleGraph 30) 5 (ghmCycleWaveInit 5 30) 35 ≠ 0 ∧
    ¬ IsEventuallySynchronized (ghmTrajectory (cycleGraph 30) 5 (ghmCycleWaveInit 5 30)) := by
  refine ⟨connected_cycleGraph_add_one,
    ghmTrajectory_cycleWaveInit_periodic (by omega) (by omega) (by norm_num), ?_,
    not_isEventuallySynchronized_ghmTrajectory_cycleWaveInit (by omega) (by omega) (by norm_num)⟩
  intro h0; have h1 := congrFun h0 ⟨1, by omega⟩
  rw [ghmTrajectory_cycleWaveInit (by omega) (by omega) (by norm_num) 35 ⟨1, by omega⟩] at h1
  exact absurd h1 (by decide)

end CompleteAndCycleWaves

end Papers.arxiv_2012_14048
