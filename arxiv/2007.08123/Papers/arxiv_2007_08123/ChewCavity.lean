module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.ChewHorizon
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Cycle Horizon & Cavity Completeness for `SphereTri`

## Main results
* `horizon_single_cycle_and_complete`: single simple horizon cycle and full cavity capture.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

private theorem horizon_cycle_no_extra {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} (hr : r < R.size) (hrS : r ∉ S)
    {cyc : List ℕ} (hcyc_ne : 0 < cyc.length) (hcyc_nd : cyc.Nodup)
    (hcyc_ed : ∀ i (hi : i < cyc.length),
      IsHorizonEdge R st r cyc[i] cyc[(i + 1) % cyc.length]!)
    (hcyc_fin : ∀ x ∈ cyc, x < R.size)
    {u_ex v_ex : ℕ} (hex : IsHorizonEdge R st r u_ex v_ex)
    (hdisj : ∀ i (hi : i < cyc.length), (cyc[i], cyc[(i + 1) % cyc.length]!) ≠ (u_ex, v_ex)) :
    False := by
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  -- Every edge `(a, b)` of `cyc` produces a globally valid finite face `(a, b, r)`!
  have hface_fin : ∀ a b, IsHorizonEdge R st r a b → a < R.size → b < R.size →
      a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ 0 < cross2D (P r) (P a) (P b) ∧
      ∀ m ∈ insert r S, m ≠ a → m ≠ b → m ≠ r →
        0 < det4Pt (L3 r) (L3 a) (L3 b) (L3 m) := by
    intro a b hab ha hb
    obtain ⟨hne, _, _, _, haS, hbS, hvf⟩ := horizon_newFace_valid hV hr hrS hab
    simp only [validSphereFace_iff, newFace_eq, ha, hb, and_self, ↓reduceIte] at hvf
    have hf := hvf.2.2.2.resolve_right (fun h ↦ by omega)
    have hccw0 := (h2D a b r ha hb hr hne (fun h ↦ hrS (h ▸ hbS hb))
      (fun h ↦ hrS (h.symm ▸ haS ha))).2.mpr hf.2.2.2.1
    refine ⟨haS ha, hbS hb, hne, by rw [cross2D_cyc]; exact hccw0, fun m hm hma hmb hmr ↦ ?_⟩
    have hmS : m ∈ S := (Finset.mem_insert.mp hm).resolve_left hmr
    have hd := (h3D a b r m ha hb hr (hV.2.2.1 m hmS) hne (fun h ↦ hrS (h ▸ haS ha)) hma.symm
      (fun h ↦ hrS (h ▸ hbS hb)) hmb.symm hmr.symm).2.mpr (hf.2.2.2.2 m hm hma hmb hmr)
    rwa [det4Pt_cyc2]
  -- Pairwise `OpenTri` disjointness of distinct finite horizon faces `(r, a₁, b₁)` and `(r, a₂,
  -- b₂)`:
  have hOT_disj : ∀ a₁ b₁ a₂ b₂, IsHorizonEdge R st r a₁ b₁ → IsHorizonEdge R st r a₂ b₂ →
      a₁ < R.size → b₁ < R.size → a₂ < R.size → b₂ < R.size → (a₁, b₁) ≠ (a₂, b₂) →
      OpenTri (P r) (P a₁) (P b₁) ∩ OpenTri (P r) (P a₂) (P b₂) = ∅ := by
    intro a₁ b₁ a₂ b₂ h1 h2 ha1 hb1 ha2 hb2 hne
    obtain ⟨ha1S, hb1S, hne1, hc1, hd1⟩ := hface_fin a₁ b₁ h1 ha1 hb1
    obtain ⟨ha2S, hb2S, hne2, hc2, hd2⟩ := hface_fin a₂ b₂ h2 ha2 hb2
    have hnc : ¬triCycEq (r, a₁, b₁) (r, a₂, b₂) := by
      rintro (he | he | he) <;> simp only [Prod.mk.injEq] at he
      · exact hne (Prod.ext he.2.1 he.2.2)
      · exact hrS (he.1 ▸ ha2S)
      · exact hrS (he.1 ▸ hb2S)
    have hge : ∀ a b, (∀ m ∈ insert r S, m ≠ a → m ≠ b → m ≠ r →
          0 < det4Pt (L3 r) (L3 a) (L3 b) (L3 m)) →
        ∀ x y z, x ∈ insert r S → y ∈ insert r S → z ∈ insert r S →
        0 ≤ det4Pt (L3 r) (L3 a) (L3 b) (L3 x) ∧
        0 ≤ det4Pt (L3 r) (L3 a) (L3 b) (L3 y) ∧
        0 ≤ det4Pt (L3 r) (L3 a) (L3 b) (L3 z) := by
      intro a b hd x y z hx hy hz
      have h0 : ∀ m ∈ insert r S, 0 ≤ det4Pt (L3 r) (L3 a) (L3 b) (L3 m) := fun m hm ↦ by
        by_cases hv : m = r ∨ m = a ∨ m = b
        · rcases hv with rfl | rfl | rfl <;> (simp only [det4Pt_eq]; linarith)
        · push Not at hv; exact (hd m hm hv.2.1 hv.2.2 hv.1).le
      exact ⟨h0 x hx, h0 y hy, h0 z hz⟩
    have hstr := exists_not_mem_of_not_triCycEq hc1 hc2 hnc
    refine openTri_disjoint_of_globalMax hc1 hc2
      (hge a₁ b₁ hd1 r a₂ b₂ (Finset.mem_insert_self r S) (Finset.mem_insert_of_mem ha2S)
        (Finset.mem_insert_of_mem hb2S))
      (hge a₂ b₂ hd2 r a₁ b₁ (Finset.mem_insert_self r S) (Finset.mem_insert_of_mem ha1S)
        (Finset.mem_insert_of_mem hb1S)) ?_
    rcases hstr with h | h | h
    · exact absurd rfl h.1
    · exact Or.inr (Or.inl (hd1 a₂ (Finset.mem_insert_of_mem ha2S) h.2.1 h.2.2 h.1))
    · exact Or.inr (Or.inr (hd1 b₂ (Finset.mem_insert_of_mem hb2S) h.2.1 h.2.2 h.1))
  -- Angle sum of `cyc` around `P r` is `≥ 2π`:
  let V : List Point2D := cyc.map P
  have hVlen : V.length = cyc.length := List.length_map _
  have hV_ccw : ∀ i (hi : i < V.length), 0 < cross2D (P r) V[i] V[(i + 1) % V.length]! := by
    intro i hi
    have hi' : i < cyc.length := by rwa [hVlen] at hi
    have hn' : (i + 1) % cyc.length < cyc.length := Nat.mod_lt _ hcyc_ne
    rw [hVlen, getElem!_pos V _ (by rw [hVlen]; exact hn')]
    simp only [V, List.getElem_map]
    have hed := hcyc_ed i hi'
    rw [getElem!_pos cyc _ hn'] at hed
    exact (hface_fin _ _ hed (hcyc_fin _ (List.getElem_mem hi'))
      (hcyc_fin _ (List.getElem_mem hn'))).2.2.2.1
  have hge2pi := ccw_cycle_angle_sum_ge_two_pi V (by rw [hVlen]; exact hcyc_ne) hV_ccw
  push_cast at hge2pi
  let L_cyc : List (Point2D × Point2D) :=
    (List.range cyc.length).map fun i ↦ (P cyc[i]!, P cyc[(i + 1) % cyc.length]!)
  have hL_sum : (L_cyc.map fun p ↦ ccwAngle (P r) p.1 p.2).sum =
      ((List.range V.length).map fun i ↦ ccwAngle (P r) V[i]! V[(i + 1) % V.length]!).sum := by
    rw [hVlen, List.map_map]
    congr 1; refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi
    have hn' := Nat.mod_lt (i + 1) hcyc_ne
    simp only [Function.comp_apply, V, getElem!_pos cyc i hi',
      getElem!_pos cyc ((i + 1) % cyc.length) hn',
      getElem!_pos (cyc.map P) i (by simp only [List.length_map]; exact hi'),
      getElem!_pos (cyc.map P) ((i + 1) % cyc.length) (by simp only [List.length_map]; exact hn'),
      List.getElem_map]
  have hL_disj : ∀ a b (ha : a < L_cyc.length) (hb : b < L_cyc.length), a ≠ b →
      OpenTri (P r) L_cyc[a].1 L_cyc[a].2 ∩ OpenTri (P r) L_cyc[b].1 L_cyc[b].2 = ∅ := by
    intro a b ha hb hab
    have ha' : a < cyc.length := by simpa [L_cyc] using ha
    have hb' : b < cyc.length := by simpa [L_cyc] using hb
    have han' := Nat.mod_lt (a + 1) hcyc_ne; have hbn' := Nat.mod_lt (b + 1) hcyc_ne
    simp only [L_cyc, List.getElem_map, List.getElem_range, getElem!_pos cyc a ha',
      getElem!_pos cyc b hb', getElem!_pos cyc ((a + 1) % cyc.length) han',
      getElem!_pos cyc ((b + 1) % cyc.length) hbn']
    have h1 := hcyc_ed a ha'; rw [getElem!_pos cyc ((a + 1) % cyc.length) han'] at h1
    have h2 := hcyc_ed b hb'; rw [getElem!_pos cyc ((b + 1) % cyc.length) hbn'] at h2
    refine hOT_disj _ _ _ _ h1 h2 (hcyc_fin _ (List.getElem_mem ha'))
      (hcyc_fin _ (List.getElem_mem han')) (hcyc_fin _ (List.getElem_mem hb'))
      (hcyc_fin _ (List.getElem_mem hbn')) (fun heq ↦ ?_)
    have hca : cyc[a] = cyc[b] := (Prod.mk.injEq .. ▸ heq).1
    exact hab ((List.Nodup.getElem_inj_iff hcyc_nd).mp hca)
  -- Now compare with `(u_ex, v_ex)`:
  obtain ⟨hne_ex, hu_le, hv_le, hnot_ex, hu_exS, hv_exS, hvf_ex⟩ :=
    horizon_newFace_valid hV hr hrS hex
  by_cases hfin_ex : u_ex < R.size ∧ v_ex < R.size
  · -- Finite extra face `(r, u_ex, v_ex)`: adding it to `L_cyc` exceeds `2π`!
    obtain ⟨_, _, _, hc_ex, _⟩ := hface_fin u_ex v_ex hex hfin_ex.1 hfin_ex.2
    have hle2pi := star_angle_sum_le_two_pi (O := P r) ((P u_ex, P v_ex) :: L_cyc)
      (fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hc_ex
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
          have hi' := List.mem_range.mp hi; have hn' := Nat.mod_lt (i + 1) hcyc_ne
          rw [getElem!_pos cyc i hi', getElem!_pos cyc _ hn']
          have hed := hcyc_ed i hi'; rw [getElem!_pos cyc _ hn'] at hed
          exact (hface_fin _ _ hed (hcyc_fin _ (List.getElem_mem hi'))
            (hcyc_fin _ (List.getElem_mem hn'))).2.2.2.1)
      (fun a b ha hb hab ↦ by
        cases a with
        | zero =>
          cases b with
          | zero => exact (hab rfl).elim
          | succ b' =>
            have hb' : b' < cyc.length := by simp [L_cyc] at hb; omega
            have hbn' := Nat.mod_lt (b' + 1) hcyc_ne
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, L_cyc, List.getElem_map,
              List.getElem_range, getElem!_pos cyc b' hb',
              getElem!_pos cyc ((b' + 1) % cyc.length) hbn']
            have hed := hcyc_ed b' hb'; rw [getElem!_pos cyc ((b' + 1) % cyc.length) hbn'] at hed
            have hd := hdisj b' hb'; rw [getElem!_pos cyc ((b' + 1) % cyc.length) hbn'] at hd
            exact hOT_disj _ _ _ _ hex hed hfin_ex.1 hfin_ex.2
              (hcyc_fin _ (List.getElem_mem hb')) (hcyc_fin _ (List.getElem_mem hbn')) hd.symm
        | succ a' =>
          cases b with
          | zero =>
            have ha' : a' < cyc.length := by simp [L_cyc] at ha; omega
            have han' := Nat.mod_lt (a' + 1) hcyc_ne
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, L_cyc, List.getElem_map,
              List.getElem_range, getElem!_pos cyc a' ha',
              getElem!_pos cyc ((a' + 1) % cyc.length) han']
            have hed := hcyc_ed a' ha'; rw [getElem!_pos cyc ((a' + 1) % cyc.length) han'] at hed
            have hd := hdisj a' ha'; rw [getElem!_pos cyc ((a' + 1) % cyc.length) han'] at hd
            exact hOT_disj _ _ _ _ hed hex (hcyc_fin _ (List.getElem_mem ha'))
              (hcyc_fin _ (List.getElem_mem han')) hfin_ex.1 hfin_ex.2 hd
          | succ b' =>
            simp only [List.getElem_cons_succ]
            exact hL_disj a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega))
    simp only [List.map_cons, List.sum_cons, hL_sum] at hle2pi
    linarith [(ccwAngle_bounds hc_ex).1]
  · -- Infinite extra face (`u_ex = k` or `v_ex = k`): puts all of `S` in one half-plane at `P r`,
    -- contradicting `2π ≤ π`!
    have hW_ex : ∃ W : Point2D, W ≠ P r ∧ ∀ m ∈ S, cross2D (P r) W (P m) ≤ 0 := by
      by_cases hvk : v_ex = R.size
      · have hult : u_ex < R.size := by omega
        simp only [validSphereFace_iff, newFace_eq, hvk, lt_self_iff_false, and_false,
          ↓reduceIte] at hvf_ex
        have hi := hvf_ex.2.2.2.resolve_left (fun h ↦ by
          rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
          · omega
          · have := hV.2.2.1 _ h'; omega)
        refine ⟨P u_ex, fun hEq ↦ maximalChain_x_inj hV.1 hult hr (fun h ↦ hrS (h ▸ hu_exS hult))
          (by have := congrArg Prod.snd hEq; simp only [P, dual2DEps_eq] at this; linarith),
          fun m hm ↦ ?_⟩
        by_cases hmu : m = u_ex
        · subst hmu; simp only [cross2D_eq]; linarith
        · have hp := (h2D u_ex r m hult hr (hV.2.2.1 m hm) (fun h ↦ hrS (h ▸ hu_exS hult))
            (fun h ↦ hrS (h.symm ▸ hm)) hmu).2.mpr
            (hi.2.2.2 m (Finset.mem_insert_of_mem hm) (fun h ↦ hrS (h ▸ hm)) hmu)
          have : cross2D (P r) (P u_ex) (P m) = -cross2D (P u_ex) (P r) (P m) := by
            simp only [cross2D_eq]; ring
          linarith
      · have huk : u_ex = R.size := by omega
        have hvlt : v_ex < R.size := by omega
        simp only [validSphereFace_iff, newFace_eq, huk, lt_self_iff_false, false_and, hvk,
          ↓reduceIte] at hvf_ex
        have hi := hvf_ex.2.2.2.resolve_left (fun h ↦ by
          rcases Finset.mem_insert.mp h.2.2.1 with h' | h'
          · omega
          · have := hV.2.2.1 _ h'; omega)
        set W : Point2D := (2 * (P r).1 - (P v_ex).1, 2 * (P r).2 - (P v_ex).2)
        refine ⟨W, fun hEq ↦ maximalChain_x_inj hV.1 hvlt hr (fun h ↦ hrS (h ▸ hv_exS hvlt))
          (by have := congrArg Prod.snd hEq; simp only [W, P, dual2DEps_eq] at this; linarith),
          fun m hm ↦ ?_⟩
        by_cases hmv : m = v_ex
        · subst hmv; simp only [W, cross2D_eq]; ring_nf; linarith
        · have hp := (h2D r v_ex m hr hvlt (hV.2.2.1 m hm) (fun h ↦ hrS (h.symm ▸ hv_exS hvlt))
            (Ne.symm hmv) (fun h ↦ hrS (h ▸ hm))).2.mpr
            (hi.2.2.2 m (Finset.mem_insert_of_mem hm) hmv (fun h ↦ hrS (h ▸ hm)))
          have : cross2D (P r) W (P m) = -cross2D (P r) (P v_ex) (P m) := by
            simp only [W, cross2D_eq]; ring
          linarith
    obtain ⟨W, hWne, hWhp⟩ := hW_ex
    have hle_pi := halfplane_angle_sum_le_pi hWne L_cyc
      (fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        have hi' := List.mem_range.mp hi; have hn' := Nat.mod_lt (i + 1) hcyc_ne
        rw [getElem!_pos cyc i hi', getElem!_pos cyc _ hn']
        have hed := hcyc_ed i hi'; rw [getElem!_pos cyc _ hn'] at hed
        exact (hface_fin _ _ hed (hcyc_fin _ (List.getElem_mem hi'))
          (hcyc_fin _ (List.getElem_mem hn'))).2.2.2.1)
      (fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        have hi' := List.mem_range.mp hi; have hn' := Nat.mod_lt (i + 1) hcyc_ne
        rw [getElem!_pos cyc i hi', getElem!_pos cyc _ hn']
        have hed := hcyc_ed i hi'; rw [getElem!_pos cyc _ hn'] at hed
        have hf := hface_fin _ _ hed (hcyc_fin _ (List.getElem_mem hi'))
          (hcyc_fin _ (List.getElem_mem hn'))
        exact ⟨hWhp _ hf.1, hWhp _ hf.2.1⟩)
      hL_disj
    rw [hL_sum] at hle_pi
    linarith [Real.pi_pos]

/-- Helper: extract a simple closed cycle of edges starting from any edge `(u₀, v₀)` in a
balanced functional finite edge set `H`. -/
private theorem extract_simple_cycle_of_balanced {H : Finset (ℕ × ℕ)}
    (_hout_uniq : ∀ u v₁ v₂, (u, v₁) ∈ H → (u, v₂) ∈ H → v₁ = v₂)
    (hin_uniq : ∀ u₁ u₂ v, (u₁, v) ∈ H → (u₂, v) ∈ H → u₁ = u₂)
    (hbal : ∀ x, (∃ u, (u, x) ∈ H) ↔ (∃ v, (x, v) ∈ H))
    {u₀ v₀ : ℕ} (h0 : (u₀, v₀) ∈ H) :
    ∃ cyc : List ℕ, 0 < cyc.length ∧ cyc.Nodup ∧ cyc[0]! = u₀ ∧
      ∀ i (hi : i < cyc.length), (cyc[i], cyc[(i + 1) % cyc.length]!) ∈ H := by
  classical
  let nxt : ℕ → ℕ := fun x ↦
    if h : ∃ v, (x, v) ∈ H then Classical.choose h else x
  have hmem_nxt : ∀ x, (∃ v, (x, v) ∈ H) → (x, nxt x) ∈ H := fun x hx ↦ by
    simp only [nxt, hx, ↓reduceDIte]; exact Classical.choose_spec hx
  have hdom : ∀ x, (∃ v, (x, v) ∈ H) → (∃ w, (nxt x, w) ∈ H) := fun x hx ↦
    (hbal (nxt x)).mp ⟨x, hmem_nxt x hx⟩
  have hiter_dom : ∀ n, ∃ w, (nxt^[n] u₀, w) ∈ H := fun n ↦ by
    induction n with
    | zero => exact ⟨v₀, h0⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact hdom _ ih
  have hiter_edge : ∀ n, (nxt^[n] u₀, nxt^[n + 1] u₀) ∈ H := fun n ↦ by
    rw [Function.iterate_succ_apply']; exact hmem_nxt _ (hiter_dom n)
  have hnxt_inj : ∀ x y, (∃ w, (x, w) ∈ H) → (∃ w, (y, w) ∈ H) → nxt x = nxt y → x = y := by
    intro x y hx hy heq
    exact hin_uniq x y (nxt x) (hmem_nxt x hx) (heq ▸ hmem_nxt y hy)
  -- Pigeonhole on `H.image Prod.fst` gives a minimal positive period `L`:
  set K := H.card
  have hex_dup : ∃ a b, a < b ∧ b ≤ K ∧ nxt^[a] u₀ = nxt^[b] u₀ := by
    by_contra hno; push Not at hno
    have hinj : Set.InjOn (fun j ↦ nxt^[j] u₀) (Finset.range (K + 1)) := by
      intro a ha b hb hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (hno a b hlt (by simp at hb; omega))
      · rfl
      · exact absurd hab.symm (hno b a hgt (by simp at ha; omega))
    have hsub : ∀ j ∈ Finset.range (K + 1), nxt^[j] u₀ ∈ H.image Prod.fst := fun j _ ↦
      Finset.mem_image.mpr ⟨(nxt^[j] u₀, nxt^[j + 1] u₀), hiter_edge j, rfl⟩
    have hc := le_trans (Finset.card_le_card_of_injOn _ hsub hinj) Finset.card_image_le
    simp only [Finset.card_range] at hc; omega
  obtain ⟨a, b, hab, _, heq⟩ := hex_dup
  have hret : nxt^[b - a] u₀ = u₀ :=
    iter_inj_cancel hdom hnxt_inj a _ _ (hiter_dom (b - a)) ⟨v₀, h0⟩
      (by rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact heq.symm)
  let Q : ℕ → Prop := fun m ↦ 0 < m ∧ nxt^[m] u₀ = u₀
  have hexQ : ∃ m, Q m := ⟨b - a, by omega, hret⟩
  let L := Nat.find hexQ
  have hL := Nat.find_spec hexQ
  let cyc := (List.range L).map fun i ↦ nxt^[i] u₀
  have hnd : cyc.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq'
    have hi' : i < L := by simpa [cyc] using hi
    have hj' : j < L := by simpa [cyc] using hj
    simp only [cyc, List.getElem_map, List.getElem_range] at heq'
    ext; dsimp only
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have h0' : nxt^[j - i] u₀ = u₀ := iter_inj_cancel hdom hnxt_inj i _ _ (hiter_dom (j - i))
        ⟨v₀, h0⟩ (by rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
                     exact heq'.symm)
      exact Nat.find_min hexQ (by omega) ⟨by omega, h0'⟩
    · rfl
    · exfalso
      have h0' : nxt^[i - j] u₀ = u₀ := iter_inj_cancel hdom hnxt_inj j _ _ (hiter_dom (i - j))
        ⟨v₀, h0⟩ (by rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
                     exact heq')
      exact Nat.find_min hexQ (by omega) ⟨by omega, h0'⟩
  have hLpos : 0 < L := hL.1
  have hLret : nxt^[L] u₀ = u₀ := hL.2
  refine ⟨cyc, by simpa [cyc] using hLpos, hnd, ?_, fun i hi ↦ ?_⟩
  · rw [getElem!_pos cyc 0 (by simpa [cyc] using hLpos)]; simp [cyc]
  · have hi' : i < L := by simpa [cyc] using hi
    have hlen : cyc.length = L := by simp [cyc]
    rw [hlen, getElem!_pos cyc ((i + 1) % L) (by rw [hlen]; exact Nat.mod_lt _ hLpos)]
    simp only [cyc, List.getElem_map, List.getElem_range]
    by_cases hi1 : i + 1 < L
    · rw [Nat.mod_eq_of_lt hi1]; exact hiter_edge i
    · rw [show (i + 1) % L = 0 by rw [show i + 1 = L by omega, Nat.mod_self],
        Function.iterate_zero_apply]
      have he := hiter_edge i
      rwa [show i + 1 = L by omega, hLret] at he

/-- **Single-cycle horizon & cavity completeness (`horizon_single_cycle_and_complete`)**:
For any `IsCavityComp R st r C`:
1. `cavityHorizon st C` forms a SINGLE simple cycle (connected under horizon-edge adjacency), and
2. `C` equals the ENTIRE set of alive faces of `st` conflicting with `r`! -/
theorem horizon_single_cycle_and_complete {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r : ℕ} (hr : r < R.size) (hrS : r ∉ S)
    {C : Finset ℕ} (hC : IsCavityComp R st r C) :
    (∀ u₁ v₁ u₂ v₂, (u₁, v₁) ∈ cavityHorizon st C → (u₂, v₂) ∈ cavityHorizon st C →
      Relation.ReflTransGen
        (fun a b : ℕ × ℕ ↦ a ∈ cavityHorizon st C ∧ b ∈ cavityHorizon st C ∧ a.2 = b.1)
        (u₁, v₁) (u₂, v₂)) ∧
    (∀ f ∈ aliveFaceSet st, faceConflicts R st.faces[f]! r → f ∈ C) := by
  classical
  obtain ⟨hH_ne, hH_bal⟩ := cavity_horizon_balanced_nonempty hV hr hrS hC
  obtain ⟨huniq_in, huniq_out⟩ := horizon_edge_unique_in_out hV hr hrS
  have hout_H : ∀ u v₁ v₂, (u, v₁) ∈ cavityHorizon st C → (u, v₂) ∈ cavityHorizon st C → v₁ = v₂ :=
    fun u v₁ v₂ h1 h2 ↦ huniq_out u v₁ v₂ (mem_cavityHorizon_imp_isHorizonEdge hC h1)
      (mem_cavityHorizon_imp_isHorizonEdge hC h2)
  have hin_H : ∀ u₁ u₂ v, (u₁, v) ∈ cavityHorizon st C → (u₂, v) ∈ cavityHorizon st C → u₁ = u₂ :=
    fun u₁ u₂ v h1 h2 ↦ huniq_in u₁ u₂ v (mem_cavityHorizon_imp_isHorizonEdge hC h1)
      (mem_cavityHorizon_imp_isHorizonEdge hC h2)
  -- Helper: NO two disjoint simple cycles of `IsHorizonEdge` edges can exist!
  have hno_two_cycles : ∀ (c₁ c₂ : List ℕ), 0 < c₁.length → c₁.Nodup →
      (∀ i (hi : i < c₁.length), IsHorizonEdge R st r c₁[i] c₁[(i + 1) % c₁.length]!) →
      0 < c₂.length → c₂.Nodup →
      (∀ i (hi : i < c₂.length), IsHorizonEdge R st r c₂[i] c₂[(i + 1) % c₂.length]!) →
      (∀ i (hi : i < c₁.length), ∀ j (hj : j < c₂.length),
        (c₁[i], c₁[(i + 1) % c₁.length]!) ≠ (c₂[j], c₂[(j + 1) % c₂.length]!)) → False := by
    intro c₁ c₂ h1ne h1nd h1ed h2ne h2nd h2ed hdisj
    -- Every vertex of a horizon edge is `≤ R.size`:
    have hc_le : ∀ (c : List ℕ), 0 < c.length →
        (∀ i (hi : i < c.length), IsHorizonEdge R st r c[i] c[(i + 1) % c.length]!) →
        ∀ x ∈ c, x ≤ R.size := fun c hcne hced x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact (horizon_newFace_valid hV hr hrS (hced i hi)).2.1
    by_cases h1k : R.size ∈ c₁
    · by_cases h2k : R.size ∈ c₂
      · -- Both cycles contain `R.size`! By `huniq_out`, their outgoing edges from `R.size` match!
        obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h1k
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h2k
        have he1 := h1ed i hi; rw [hi_eq] at he1
        have he2 := h2ed j hj; rw [hj_eq] at he2
        have hveq := huniq_out R.size _ _ he1 he2
        exact hdisj i hi j hj (Prod.ext (hi_eq.trans hj_eq.symm) hveq)
      · -- `c₂` is purely finite, contradicting `horizon_cycle_no_extra` with an edge of `c₁`!
        have h2fin : ∀ x ∈ c₂, x < R.size := fun x hx ↦
          lt_of_le_of_ne (hc_le c₂ h2ne h2ed x hx) (fun h ↦ h2k (h ▸ hx))
        exact horizon_cycle_no_extra hV hr hrS h2ne h2nd h2ed h2fin (h1ed 0 h1ne)
          (fun j hj heq ↦ hdisj 0 h1ne j hj heq.symm)
    · -- `c₁` is purely finite!
      have h1fin : ∀ x ∈ c₁, x < R.size := fun x hx ↦
        lt_of_le_of_ne (hc_le c₁ h1ne h1ed x hx) (fun h ↦ h1k (h ▸ hx))
      exact horizon_cycle_no_extra hV hr hrS h1ne h1nd h1ed h1fin (h2ed 0 h2ne)
        (fun i hi heq ↦ hdisj i hi 0 h2ne heq)
  constructor
  · -- Part 1: Any two edges `(u₁, v₁), (u₂, v₂) ∈ cavityHorizon st C` lie on the SAME cycle!
    intro u₁ v₁ u₂ v₂ h1 h2
    obtain ⟨c₁, hc1_ne, hc1_nd, hc1_0, hc1_ed⟩ :=
      extract_simple_cycle_of_balanced hout_H hin_H hH_bal h1
    have hreach : ∀ k (hk : k < c₁.length),
        Relation.ReflTransGen
          (fun a b : ℕ × ℕ ↦ a ∈ cavityHorizon st C ∧ b ∈ cavityHorizon st C ∧ a.2 = b.1)
          (u₁, v₁) (c₁[k], c₁[(k + 1) % c₁.length]!) := by
      intro k; induction k with
      | zero =>
        intro hk
        have h0_eq : c₁[0] = u₁ := by rw [← getElem!_pos c₁ 0 hk]; exact hc1_0
        have he0 := hc1_ed 0 hk; rw [h0_eq] at he0
        have hv0 : c₁[(0 + 1) % c₁.length]! = v₁ := hout_H u₁ _ v₁ he0 h1
        rw [h0_eq, hv0]
      | succ m ih =>
        intro hm
        have hstep := ih (by omega)
        have hmod : (m + 1) % c₁.length = m + 1 := Nat.mod_eq_of_lt hm
        refine hstep.tail ⟨hc1_ed m (by omega), hc1_ed (m + 1) hm, ?_⟩
        rw [hmod, getElem!_pos c₁ (m + 1) hm]
    by_cases hhit : ∃ k < c₁.length, (c₁[k]!, c₁[(k + 1) % c₁.length]!) = (u₂, v₂)
    · obtain ⟨k, hk, hkeq⟩ := hhit
      rw [getElem!_pos c₁ k hk] at hkeq
      rw [← hkeq]; exact hreach k hk
    · exfalso; push Not at hhit
      obtain ⟨c₂, hc2_ne, hc2_nd, hc2_0, hc2_ed⟩ :=
        extract_simple_cycle_of_balanced hout_H hin_H hH_bal h2
      -- Since `c₁` misses `(u₂, v₂)` and edges are functional/injective, `c₁` and `c₂` are
      -- completely edge-disjoint!
      have hc_disj : ∀ i (hi : i < c₁.length), ∀ j (hj : j < c₂.length),
          (c₁[i], c₁[(i + 1) % c₁.length]!) ≠ (c₂[j], c₂[(j + 1) % c₂.length]!) := by
        intro i hi j hj heq
        -- Walking backward `j` steps from `c₂[j] = c₁[i]` lands at `c₂[0] = u₂` inside `c₁`!
        have hwalk : ∀ t, ∃ idx < c₁.length, c₁[idx]! = c₂[(j +
          c₂.length - t % c₂.length) % c₂.length]! := by
          intro t; induction t with
          | zero =>
            refine ⟨i, hi, ?_⟩
            rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj,
              getElem!_pos c₁ i hi, getElem!_pos c₂ j hj]
            exact (Prod.mk.injEq .. ▸ heq).1
          | succ s ih =>
            obtain ⟨idx, hidx, hidx_eq⟩ := ih
            set q := (j + c₂.length - s % c₂.length) % c₂.length
            set q_prev := (q + c₂.length - 1) % c₂.length
            set idx_prev := (idx + c₁.length - 1) % c₁.length
            have hq_lt : q < c₂.length := Nat.mod_lt _ hc2_ne
            have hqp_lt : q_prev < c₂.length := Nat.mod_lt _ hc2_ne
            have hip_lt : idx_prev < c₁.length := Nat.mod_lt _ hc1_ne
            have h1_ed := hc1_ed idx_prev hip_lt
            have h2_ed := hc2_ed q_prev hqp_lt
            have hm1 : (idx_prev + 1) % c₁.length = idx := by
              dsimp only [idx_prev]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show idx + c₁.length - 1 + 1 = idx + c₁.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
            have hm2 : (q_prev + 1) % c₂.length = q := by
              dsimp only [q_prev]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show q + c₂.length - 1 + 1 = q + c₂.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
            rw [hm1] at h1_ed; rw [hm2] at h2_ed
            have hpre_eq : c₁[idx_prev] = c₂[q_prev] :=
              hin_H _ _ c₁[idx]! h1_ed (by rwa [hidx_eq])
            have hqp_eq : q_prev = (j + c₂.length - (s + 1) % c₂.length) % c₂.length := by
              dsimp only [q_prev, q]
              have hlt1 : s % c₂.length < c₂.length := Nat.mod_lt _ hc2_ne
              by_cases hs1 : s % c₂.length + 1 < c₂.length
              · have hm_s : (s + 1) % c₂.length = s % c₂.length + 1 := by
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c₂.length by omega)]
                  exact Nat.mod_eq_of_lt hs1
                rw [hm_s]
                -- Directly verify modulo `c₂.length` by adding `1` to both sides:
                have hadd : ((j + c₂.length - s % c₂.length) % c₂.length + c₂.length - 1 + 1) %
                    c₂.length = ((j + c₂.length - (s % c₂.length + 1)) % c₂.length + 1) %
                    c₂.length := by
                  rw [show (j + c₂.length - s % c₂.length) % c₂.length + c₂.length - 1 + 1 =
                      (j + c₂.length - s % c₂.length) % c₂.length + c₂.length by omega,
                    Nat.add_mod_right, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show j + c₂.length - (s % c₂.length + 1) + 1 = j + c₂.length - s % c₂.length by
                      omega]
                have hltL : ((j + c₂.length - s % c₂.length) % c₂.length + c₂.length - 1) %
                    c₂.length < c₂.length := Nat.mod_lt _ hc2_ne
                have hltR : (j + c₂.length - (s % c₂.length + 1)) % c₂.length < c₂.length :=
                  Nat.mod_lt _ hc2_ne
                have h1' : (((j + c₂.length - s % c₂.length) % c₂.length + c₂.length - 1) %
                    c₂.length + 1) % c₂.length =
                    ((j + c₂.length - (s % c₂.length + 1)) % c₂.length + 1) % c₂.length := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd]
                -- If `(x + 1) % m = (y + 1) % m` for `x, y < m`, then `x = y`!
                have hcancel1 : ∀ x y m, x < m → y < m → (x + 1) % m = (y + 1) % m → x = y := by
                  intro x y m hx hy hm'
                  by_cases hx1 : x + 1 < m <;> by_cases hy1 : y + 1 < m
                  · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hm'; omega
                  · rw [Nat.mod_eq_of_lt hx1, show y + 1 = m by omega, Nat.mod_self] at hm'; omega
                  · rw [show x + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hm'; omega
                  · omega
                exact hcancel1 _ _ c₂.length hltL hltR h1'
              · have hs_eq : s % c₂.length + 1 = c₂.length := by omega
                have hm_s : (s + 1) % c₂.length = 0 := by
                  rw [Nat.add_mod]
                  by_cases h1c : c₂.length = 1
                  · rw [h1c]; exact Nat.mod_one _
                  · rw [Nat.mod_eq_of_lt (by omega : 1 < c₂.length), hs_eq, Nat.mod_self]
                rw [hm_s, Nat.sub_zero, Nat.add_mod_right]
                have hltL : ((j + c₂.length - s % c₂.length) % c₂.length + c₂.length - 1) %
                    c₂.length < c₂.length := Nat.mod_lt _ hc2_ne
                have h1' : (((j + c₂.length - s % c₂.length) % c₂.length + c₂.length - 1) %
                    c₂.length + 1) % c₂.length = (j % c₂.length + 1) % c₂.length := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show (j + c₂.length - s % c₂.length) % c₂.length + c₂.length - 1 + 1 =
                      (j + c₂.length - s % c₂.length) % c₂.length + c₂.length by omega,
                    Nat.add_mod_right, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show j + c₂.length - s % c₂.length = j + 1 by omega]
                have hcancel1 : ∀ x y m, x < m → y < m → (x + 1) % m = (y + 1) % m → x = y := by
                  intro x y m hx hy hm'
                  by_cases hx1 : x + 1 < m <;> by_cases hy1 : y + 1 < m
                  · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hm'; omega
                  · rw [Nat.mod_eq_of_lt hx1, show y + 1 = m by omega, Nat.mod_self] at hm'; omega
                  · rw [show x + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hm'; omega
                  · omega
                exact hcancel1 _ _ c₂.length hltL (Nat.mod_lt _ hc2_ne) h1'
            refine ⟨idx_prev, hip_lt, ?_⟩
            rw [← hqp_eq, getElem!_pos c₁ idx_prev hip_lt, getElem!_pos c₂ q_prev hqp_lt]
            exact hpre_eq
        obtain ⟨k, hk, hk_eq⟩ := hwalk j
        rw [Nat.mod_eq_of_lt hj, show j + c₂.length - j = c₂.length by omega, Nat.mod_self,
          hc2_0] at hk_eq
        have he_k := hc1_ed k hk
        rw [← getElem!_pos c₁ k hk, hk_eq] at he_k
        have hv_k := hout_H u₂ _ v₂ he_k h2
        exact hhit k hk (Prod.ext hk_eq hv_k)
      exact hno_two_cycles c₁ c₂ hc1_ne hc1_nd
        (fun i hi ↦ mem_cavityHorizon_imp_isHorizonEdge hC (hc1_ed i hi))
        hc2_ne hc2_nd (fun j hj ↦ mem_cavityHorizon_imp_isHorizonEdge hC (hc2_ed j hj)) hc_disj
  · -- Part 2: Every conflicting alive face `f` belongs to `C`!
    intro f_bad hf_bad hconf_bad
    by_contra hnotC
    -- Take the connected component `C_bad` of `f_bad` in `{g ∈ aliveFaceSet st | faceConflicts g
    -- r}`:
    let ConfAdj : ℕ → ℕ → Prop := fun a b ↦
      TwinAdj st a b ∧ faceConflicts R st.faces[a]! r ∧ faceConflicts R st.faces[b]! r
    let C_bad : Finset ℕ := (aliveFaceSet st).filter
      (fun g ↦ Relation.ReflTransGen ConfAdj f_bad g)
    have hCbad_ne : C_bad.Nonempty :=
      ⟨f_bad, Finset.mem_filter.mpr ⟨hf_bad, Relation.ReflTransGen.refl⟩⟩
    have hCbad_sub : C_bad ⊆ aliveFaceSet st := Finset.filter_subset _ _
    have hCbad_conf : ∀ g ∈ C_bad, faceConflicts R st.faces[g]! r := fun g hg ↦ by
      have hp := (Finset.mem_filter.mp hg).2
      cases hp with
      | refl => exact hconf_bad
      | tail _ hstep => exact hstep.2.2
    have hCbad_closed : ∀ g ∈ C_bad, ∀ e < 3, (st.twins[3 * g + e]!).1 ∉ C_bad →
        ¬faceConflicts R st.faces[(st.twins[3 * g + e]!).1]! r := by
      intro g hg e he hout hconf'
      have hga := (Finset.mem_filter.mp hg).1
      have htw := hV.2.2.2.2.2.2.2.2.1 g (Finset.mem_range.mp (Finset.mem_filter.mp hga).1)
        (Finset.mem_filter.mp hga).2 e he
      have hta : TwinAdj st g (st.twins[3 * g + e]!).1 :=
        ⟨Finset.mem_range.mp (Finset.mem_filter.mp hga).1, (Finset.mem_filter.mp hga).2,
          htw.1, htw.2.1, e, he, rfl⟩
      have hreach' : Relation.ReflTransGen ConfAdj f_bad (st.twins[3 * g + e]!).1 :=
        (Finset.mem_filter.mp hg).2.tail ⟨hta, hCbad_conf g hg, hconf'⟩
      exact hout (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htw.1, htw.2.1⟩, hreach'⟩)
    have hCbad : IsCavityComp R st r C_bad := ⟨hCbad_ne, hCbad_sub, hCbad_conf, hCbad_closed⟩
    -- `C` and `C_bad` are disjoint (since `C` is closed under conflicting twins and `f_bad ∉ C`)!
    have hdisj_C : ∀ g ∈ C_bad, g ∉ C := by
      intro g hg
      have hp := (Finset.mem_filter.mp hg).2
      clear hg
      induction hp with
      | refl => exact hnotC
      | @tail a b _ hstep ih =>
        intro hbC
        obtain ⟨⟨ha_lt, ha_al, hb_lt, hb_al, e, he, htw_ab⟩, hca, _⟩ := hstep
        have htw := hV.2.2.2.2.2.2.2.2.1 a ha_lt ha_al e he
        have hback := htw.2.2.2.1
        rw [htw_ab] at hback
        have ha_notC : a ∉ C := ih
        have hnc_a := hC.2.2.2 b hbC (st.twins[3 * a + e]!).2 htw.2.2.1
          (by rw [hback]; exact ha_notC)
        rw [hback] at hnc_a
        exact hnc_a hca
    -- Extract one cycle from `cavityHorizon st C` and one from `cavityHorizon st C_bad`:
    obtain ⟨hB_ne, hB_bal⟩ := cavity_horizon_balanced_nonempty hV hr hrS hCbad
    obtain ⟨⟨u₁, v₁⟩, h1⟩ := hH_ne
    obtain ⟨⟨u₂, v₂⟩, h2⟩ := hB_ne
    have hout_B : ∀ u x y, (u, x) ∈ cavityHorizon st C_bad → (u, y) ∈ cavityHorizon st C_bad →
        x = y := fun u x y hx hy ↦ huniq_out u x y (mem_cavityHorizon_imp_isHorizonEdge hCbad hx)
          (mem_cavityHorizon_imp_isHorizonEdge hCbad hy)
    have hin_B : ∀ x y v, (x, v) ∈ cavityHorizon st C_bad → (y, v) ∈ cavityHorizon st C_bad →
        x = y := fun x y v hx hy ↦ huniq_in x y v (mem_cavityHorizon_imp_isHorizonEdge hCbad hx)
          (mem_cavityHorizon_imp_isHorizonEdge hCbad hy)
    obtain ⟨c₁, hc1_ne, hc1_nd, _, hc1_ed⟩ :=
      extract_simple_cycle_of_balanced hout_H hin_H hH_bal h1
    obtain ⟨c₂, hc2_ne, hc2_nd, _, hc2_ed⟩ :=
      extract_simple_cycle_of_balanced hout_B hin_B hB_bal h2
    -- `cavityHorizon st C` and `cavityHorizon st C_bad` are disjoint (since `C ∩ C_bad = ∅`, and
    -- no two distinct alive faces of `SphereTriValid` can share the same directed edge!):
    -- Wait: even faster — use `horizon_edge_unique_in_out`? No, if `(u, v)` were in BOTH `H(C)`
    -- and `H(C_bad)`, then `f₁ ∈ C` and `f₂ ∈ C_bad` (`f₁ ≠ f₂` by `hdisj_C`) share directed
    -- edge `(u, v)` — ALREADY impossible by `hH_inj` on `C ∪ C_bad`!
    have hdisj_H : ∀ a b, (a, b) ∈ cavityHorizon st C → (a, b) ∈ cavityHorizon st C_bad →
      False := by
      intro a b ha hb
      simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at ha hb
      obtain ⟨⟨f₁, e₁⟩, ⟨⟨hf1, he1⟩, _⟩, hte1⟩ := ha
      obtain ⟨⟨f₂, e₂⟩, ⟨⟨hf2, he2⟩, _⟩, hte2⟩ := hb
      have hfne : f₁ ≠ f₂ := fun heq ↦ hdisj_C f₂ hf2 (heq ▸ hf1)
      have hsp1 := hV.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC.2.1 hf1)).1) (Finset.mem_filter.mp (hC.2.1 hf1)).2
      have hsp2 := hV.2.2.2.2.2.2.1 f₂ (Finset.mem_range.mp (Finset.mem_filter.mp
        (hCbad.2.1 hf2)).1) (Finset.mem_filter.mp (hCbad.2.1 hf2)).2
      -- Both `f₁, f₂` have directed edge `(a, b)`, so their twins `(f'₁, e'₁)` and `(f'₂, e'₂)`
      -- both have directed edge `(b, a)`; reuse the 4-case contradiction on `f₁ ≠ f₂`:
      -- Better: `C ∪ C_bad` is ALSO an `IsCavityComp`, and we just proved `triEdge` is injective
      -- on distinct faces of `SphereTriValid`! Let's prove that tiny 5-line fact directly here:
      have htw1 := hV.2.2.2.2.2.2.2.2.1 f₁
        (Finset.mem_range.mp (Finset.mem_filter.mp (hC.2.1 hf1)).1)
        (Finset.mem_filter.mp (hC.2.1 hf1)).2 e₁ he1
      have htw2 := hV.2.2.2.2.2.2.2.2.1 f₂
        (Finset.mem_range.mp (Finset.mem_filter.mp (hCbad.2.1 hf2)).1)
        (Finset.mem_filter.mp (hCbad.2.1 hf2)).2 e₂ he2
      obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ :=
        exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
      let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
      let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
      have hncyc := hV.2.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp
        (hC.2.1 hf1)).1) f₂ (Finset.mem_range.mp (Finset.mem_filter.mp (hCbad.2.1 hf2)).1)
        (Finset.mem_filter.mp (hC.2.1 hf1)).2 (Finset.mem_filter.mp (hCbad.2.1 hf2)).2 hfne
      have hrot : ∀ (t : ℕ × ℕ × ℕ) (slot : ℕ), slot < 3 → triEdge t slot = (a, b) →
          t = (a, b, triVert t ((slot + 2) % 3)) ∨
          t = (b, triVert t ((slot + 2) % 3), a) ∨
          t = (triVert t ((slot + 2) % 3), a, b) := fun t slot hsl hte ↦ by
        rcases (show slot = 0 ∨ slot = 1 ∨ slot = 2 by omega) with rfl | rfl | rfl <;>
          simp only [triEdge_eq, Prod.mk.injEq] at hte
        · exact Or.inl (Prod.ext hte.1 (Prod.ext hte.2 rfl))
        · exact Or.inr (Or.inr (Prod.ext rfl (Prod.ext hte.1 hte.2)))
        · exact Or.inr (Or.inl (Prod.ext hte.2 (Prod.ext rfl hte.1)))
      have h1r := hrot _ e₁ he1 hte1; have h2r := hrot _ e₂ he2 hte2
      set w₁ := triVert st.faces[f₁]! ((e₁ + 2) % 3)
      set w₂ := triVert st.faces[f₂]! ((e₂ + 2) % 3)
      have hw_ne : w₁ ≠ w₂ := fun hweq ↦ by
        rw [hweq] at h1r
        rcases h1r with h1r | h1r | h1r <;> rcases h2r with h2r | h2r | h2r <;>
          rw [h1r, h2r] at hncyc <;>
          exact hncyc (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
            exact Or.inr (Or.inr rfl))
      rcases hsp1.2.2.2 with hfin1 | hinf1 <;> rcases hsp2.2.2.2 with hfin2 | hinf2
      · have hget : ∀ (t : ℕ × ℕ × ℕ) (w : ℕ),
            (t = (a, b, w) ∨ t = (b, w, a) ∨ t = (w, a, b)) →
            (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
              ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
                lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) →
            a ∈ S ∧ b ∈ S ∧ w ∈ S ∧ a ≠ b ∧ b ≠ w ∧ w ≠ a ∧
            ∀ m ∈ S, m ≠ a → m ≠ b → m ≠ w → 0 < det4Pt (L3 a) (L3 b) (L3 w) (L3 m) := by
          intro t w hor ⟨h1', h2', h3', n1, n2, n3, hlo⟩
          have hpos : ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
              0 < det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 m) := fun m hm c1 c2 c3 ↦
            (h3D _ _ _ _ (hV.2.2.1 _ h1') (hV.2.2.1 _ h2') (hV.2.2.1 _ h3') (hV.2.2.1 m hm)
              n1 n3.symm c1.symm n2 c2.symm c3.symm).2.mpr (hlo m hm c1 c2 c3)
          rcases hor with rfl | rfl | rfl
          · exact ⟨h1', h2', h3', n1, n2, n3, hpos⟩
          · exact ⟨h3', h1', h2', n3, n1, n2, fun m hm c1 c2 c3 ↦ by
              rw [det4Pt_cyc2]; exact hpos m hm c2 c3 c1⟩
          · exact ⟨h2', h3', h1', n2, n3, n1, fun m hm c1 c2 c3 ↦ by
              rw [det4Pt_cyc1]; exact hpos m hm c3 c1 c2⟩
        obtain ⟨_, _, hw1S, _, hbw1, hw1a, hd1⟩ := hget _ w₁ h1r
          ⟨hfin1.1, hfin1.2.1, hfin1.2.2.1, hsp1.1, hsp1.2.1, hsp1.2.2.1, hfin1.2.2.2.2⟩
        obtain ⟨_, _, hw2S, _, hbw2, hw2a, hd2⟩ := hget _ w₂ h2r
          ⟨hfin2.1, hfin2.2.1, hfin2.2.2.1, hsp2.1, hsp2.2.1, hsp2.2.2.1, hfin2.2.2.2.2⟩
        have hp1 := hd1 w₂ hw2S hw2a hbw2.symm hw_ne.symm
        have hp2 := hd2 w₁ hw1S hw1a hbw1.symm hw_ne
        have : det4Pt (L3 a) (L3 b) (L3 w₁) (L3 w₂) = -det4Pt (L3 a) (L3 b) (L3 w₂) (L3 w₁) := by
          simp only [det4Pt_eq]; ring
        linarith
      · have hab_lt : a < R.size ∧ b < R.size := by
          rcases h1r with h | h | h <;> rw [h] at hfin1
          · exact ⟨hV.2.2.1 _ hfin1.1, hV.2.2.1 _ hfin1.2.1⟩
          · exact ⟨hV.2.2.1 _ hfin1.2.2.1, hV.2.2.1 _ hfin1.1⟩
          · exact ⟨hV.2.2.1 _ hfin1.2.1, hV.2.2.1 _ hfin1.2.2.1⟩
        have he2_0 : e₂ = 0 := by
          rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with hh | hh | hh
          · exact hh
          · rw [hh] at hte2; simp only [triEdge_eq, hinf2.2.2.1, Prod.mk.injEq] at hte2; omega
          · rw [hh] at hte2; simp only [triEdge_eq, hinf2.2.2.1, Prod.mk.injEq] at hte2; omega
        rw [he2_0] at hte2; simp only [triEdge_eq, Prod.mk.injEq] at hte2
        have hccw1 : 0 < cross2D (P a) (P b) (P w₁) ∧ w₁ ∈ S ∧ w₁ ≠ a ∧ w₁ ≠ b := by
          have hc := (h2D _ _ _ (hV.2.2.1 _ hfin1.1) (hV.2.2.1 _ hfin1.2.1) (hV.2.2.1 _ hfin1.2.2.1)
            hsp1.1 hsp1.2.1 hsp1.2.2.1).2.mpr hfin1.2.2.2.1
          rcases h1r with h | h | h <;> rw [h] at hc hfin1 hsp1
          · exact ⟨hc, hfin1.2.2.1, hsp1.2.2.1, hsp1.2.1.symm⟩
          · exact ⟨by rw [cross2D_cyc]; exact hc, hfin1.2.1, hsp1.2.1, hsp1.1.symm⟩
          · exact ⟨by rw [← cross2D_cyc]; exact hc, hfin1.1, hsp1.1, hsp1.2.2.1.symm⟩
        have hsup := hinf2.2.2.2 w₁ hccw1.2.1 (hte2.1.symm ▸ hccw1.2.2.1)
          (hte2.2.symm ▸ hccw1.2.2.2)
        rw [hte2.1, hte2.2] at hsup
        have hp2 := (h2D b a w₁ hab_lt.2 hab_lt.1 (hV.2.2.1 _ hccw1.2.1)
          (by rw [← hte2.1, ← hte2.2]; exact hsp2.1.symm) hccw1.2.2.1.symm hccw1.2.2.2).2.mpr hsup
        have : cross2D (P a) (P b) (P w₁) = -cross2D (P b) (P a) (P w₁) := by
          simp only [cross2D_eq]; ring
        linarith
      · have hab_lt : a < R.size ∧ b < R.size := by
          rcases h2r with h | h | h <;> rw [h] at hfin2
          · exact ⟨hV.2.2.1 _ hfin2.1, hV.2.2.1 _ hfin2.2.1⟩
          · exact ⟨hV.2.2.1 _ hfin2.2.2.1, hV.2.2.1 _ hfin2.1⟩
          · exact ⟨hV.2.2.1 _ hfin2.2.1, hV.2.2.1 _ hfin2.2.2.1⟩
        have he1_0 : e₁ = 0 := by
          rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with hh | hh | hh
          · exact hh
          · rw [hh] at hte1; simp only [triEdge_eq, hinf1.2.2.1, Prod.mk.injEq] at hte1; omega
          · rw [hh] at hte1; simp only [triEdge_eq, hinf1.2.2.1, Prod.mk.injEq] at hte1; omega
        rw [he1_0] at hte1; simp only [triEdge_eq, Prod.mk.injEq] at hte1
        have hccw2 : 0 < cross2D (P a) (P b) (P w₂) ∧ w₂ ∈ S ∧ w₂ ≠ a ∧ w₂ ≠ b := by
          have hc := (h2D _ _ _ (hV.2.2.1 _ hfin2.1) (hV.2.2.1 _ hfin2.2.1) (hV.2.2.1 _ hfin2.2.2.1)
            hsp2.1 hsp2.2.1 hsp2.2.2.1).2.mpr hfin2.2.2.2.1
          rcases h2r with h | h | h <;> rw [h] at hc hfin2 hsp2
          · exact ⟨hc, hfin2.2.2.1, hsp2.2.2.1, hsp2.2.1.symm⟩
          · exact ⟨by rw [cross2D_cyc]; exact hc, hfin2.2.1, hsp2.2.1, hsp2.1.symm⟩
          · exact ⟨by rw [← cross2D_cyc]; exact hc, hfin2.1, hsp2.1, hsp2.2.2.1.symm⟩
        have hsup := hinf1.2.2.2 w₂ hccw2.2.1 (hte1.1.symm ▸ hccw2.2.2.1)
          (hte1.2.symm ▸ hccw2.2.2.2)
        rw [hte1.1, hte1.2] at hsup
        have hp1 := (h2D b a w₂ hab_lt.2 hab_lt.1 (hV.2.2.1 _ hccw2.2.1)
          (by rw [← hte1.1, ← hte1.2]; exact hsp1.1.symm) hccw2.2.2.1.symm hccw2.2.2.2).2.mpr hsup
        have : cross2D (P a) (P b) (P w₂) = -cross2D (P b) (P a) (P w₂) := by
          simp only [cross2D_eq]; ring
        linarith
      · have hf1_inf : f₁ ∈ aliveInfFaceSet R.size st :=
          Finset.mem_filter.mpr ⟨hC.2.1 hf1, hinf1.2.2.1⟩
        have hf2_inf : f₂ ∈ aliveInfFaceSet R.size st :=
          Finset.mem_filter.mpr ⟨hCbad.2.1 hf2, hinf2.2.2.1⟩
        have heq_e : e₁ = e₂ := by
          have h1_lt : st.faces[f₁]!.1 < R.size ∧ st.faces[f₁]!.2.1 < R.size :=
            ⟨hV.2.2.1 _ hinf1.1, hV.2.2.1 _ hinf1.2.1⟩
          have h2_lt : st.faces[f₂]!.1 < R.size ∧ st.faces[f₂]!.2.1 < R.size :=
            ⟨hV.2.2.1 _ hinf2.1, hV.2.2.1 _ hinf2.2.1⟩
          rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
          simp only [triEdge_eq, hinf1.2.2.1, hinf2.2.2.1, Prod.mk.injEq] at hte1 hte2 <;> omega
        subst heq_e
        rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl
        · simp only [triEdge_eq, Prod.mk.injEq] at hte1 hte2
          exact hfne
            ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).1 (hte1.1.trans hte2.1.symm))
        · simp only [triEdge_eq, Prod.mk.injEq] at hte1 hte2
          exact hfne
            ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).2 (hte1.1.trans hte2.1.symm))
        · simp only [triEdge_eq, Prod.mk.injEq] at hte1 hte2
          exact hfne
            ((sphereTriValid_inf_unique_at_vert hV hf1_inf hf2_inf).1 (hte1.2.trans hte2.2.symm))
    exact hno_two_cycles c₁ c₂ hc1_ne hc1_nd
      (fun i hi ↦ mem_cavityHorizon_imp_isHorizonEdge hC (hc1_ed i hi))
      hc2_ne hc2_nd (fun j hj ↦ mem_cavityHorizon_imp_isHorizonEdge hCbad (hc2_ed j hj))
      (fun i hi j hj heq ↦ hdisj_H _ _ (hc1_ed i hi) (heq ▸ hc2_ed j hj))


end

end Papers.arxiv_2007_08123
