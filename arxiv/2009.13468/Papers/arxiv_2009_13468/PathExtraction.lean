module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Samitha Samaranayake,
   "Shareability Network Based Decomposition Approach for Solving Large-scale Single School
   Routing Problems", arXiv:2009.13468v2, https://arxiv.org/abs/2009.13468, DOI:
   https://doi.org/10.1016/j.trc.2022.103691. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_13468.PathArcIndicators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Subtour-Elimination Path Extraction for the Section 3 SSRP ILP

Graph-theoretic extraction of a single simple depot-to-school pickup path from a feasible decision
of the Section 3 Single School Routing Problem (SSRP) ILP (eqs. (1)–(13)):

1. **Unique binary selector**: `exists_unique_one_of_sum_binary_eq_one` extracting the unique
   element with value `1` from a `{0, 1}`-valued sum equal to `1`.
2. **Single-bus simple-path extraction**: `extract_bus_simple_path` showing that whenever bus `k`
   visits an intermediate vertex (`dv.y v₀ k = 1`) under depot-to-school boundary conditions and
   nonempty-subset subtour elimination (eq. (4)), its entire visited set `vis` forms a single
   duplicate-free pickup path `u` from `depot` to `school` whose open-route travel time plus stop
   pickup delays satisfies `≤ maxTravelTime` and whose open-route distance is bounded by the ILP
   arc-distance sum.

## Main declarations

- `exists_unique_one_of_sum_binary_eq_one`.
- `extract_bus_simple_path`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 3 eqs. (2)–(5),
  lines 421–424; Section 4.2, lines 611–671).

## Formalization notes

- See `README.md` (`## Formalization Notes`, Notes 1 and 5).
-/

public section

namespace Papers.arxiv_2009_13468

open Optimization

section PathExtraction

variable {V Student Bus AltMode : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable [Fintype Student] [Fintype Bus] [Fintype AltMode]
variable (inst : SbrpInstance V Student Bus AltMode) (hconn : Quiver.IsStronglyConnected V)

/-- If a `{0, 1}`-valued function on a finite set `S` sums to `1`, there is a unique `a ∈ S`
with `f a = 1`. -/
theorem exists_unique_one_of_sum_binary_eq_one {α : Type*} {S : Finset α} {f : α → ℝ}
    (hbin : ∀ a ∈ S, IsBinary (f a)) (hsum : ∑ a ∈ S, f a = 1) :
    ∃ a ∈ S, f a = 1 ∧ ∀ b ∈ S, f b = 1 → b = a := by
  classical
  obtain ⟨a, haS, ha1⟩ : ∃ a ∈ S, f a = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ a ∈ S, f a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ (hbin a ha).resolve_right (hall a ha)
    linarith
  refine ⟨a, haS, ha1, fun b hbS hb1 ↦ by_contra fun hne ↦ ?_⟩
  have h2 : (2 : ℝ) ≤ ∑ x ∈ S, f x :=
    (by rw [Finset.sum_pair (Ne.symm hne), ha1, hb1]; norm_num :
      ∑ x ∈ ({a, b} : Finset α), f x = 2) ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset_iff.mpr ⟨haS, Finset.singleton_subset_iff.mpr hbS⟩)
      fun x hx _ ↦ (hbin x hx).nonneg
  linarith

omit [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] in
private lemma chain_no_repeat {N : Finset V} {x : V → V → ℝ}
    (hxbin : ∀ i ∈ N, ∀ j ∈ N, IsBinary (x i j))
    (hsubtour : ∀ Q ⊆ N, Q.Nonempty → ∑ i ∈ Q, ∑ j ∈ Q, x i j ≤ (Q.card : ℝ) - 1)
    {L : List V} (hLN : ∀ v ∈ L, v ∈ N)
    (harc : ∀ p ∈ L.zip L.tail, x p.1 p.2 = 1) : L.Nodup := by
  classical
  induction L with
  | nil => exact .nil
  | cons a t ih =>
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, ih (fun v hv ↦ hLN v (List.mem_cons_of_mem a hv))
      fun p hp ↦ harc p (by
        cases t with | nil => simp at hp | cons _ _ => exact List.mem_cons_of_mem _ hp)⟩
    have hsplit : ∃ pre post : List V, t = pre ++ a :: post := by
      clear ih harc hLN; induction t with
      | nil => cases ha
      | cons b r ih' =>
        rcases List.mem_cons.mp ha with rfl | hr
        · exact ⟨[], r, rfl⟩
        · obtain ⟨pre, post, hreq⟩ := ih' hr; exact ⟨b :: pre, post, by simp [hreq]⟩
    obtain ⟨pre, post, rfl⟩ := hsplit
    let C : Finset V := (a :: pre).toFinset
    have hCN : C ⊆ N := fun v hv ↦ hLN v (by
      rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl | hp
      exacts [List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_append_left _ hp)])
    have hzip : ∀ b (l : List V), ∀ v ∈ b :: l, ∃ w ∈ b :: l,
        (v, w) ∈ (b :: (l ++ b :: post)).zip (l ++ b :: post) := fun b l ↦ by
      have hgen : ∀ (m : List V) (hd : V), ∀ v ∈ hd :: m, ∃ w ∈ m ++ [b],
          (v, w) ∈ (hd :: (m ++ b :: post)).zip (m ++ b :: post) := by
        intro m; induction m with
        | nil =>
          intro hd v hv; obtain rfl := List.mem_singleton.mp hv; exact ⟨b, by simp, by simp⟩
        | cons c r ihr =>
          intro hd v hv; rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨c, by simp, by simp⟩
          · obtain ⟨w, hw, hp⟩ := ihr c v hv'
            exact ⟨w, List.mem_cons_of_mem c hw, List.mem_cons_of_mem _ hp⟩
      intro v hv; obtain ⟨w, hw, hp⟩ := hgen l b v hv; refine ⟨w, ?_, hp⟩
      rcases List.mem_append.mp hw with hm | hb
      · exact List.mem_cons_of_mem b hm
      · rw [List.mem_singleton.mp hb]; exact List.mem_cons_self ..
    have hle : (C.card : ℝ) ≤ ∑ i ∈ C, ∑ j ∈ C, x i j := by
      calc (C.card : ℝ) = ∑ _i ∈ C, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ C, ∑ j ∈ C, x i j := Finset.sum_le_sum fun i hi ↦ by
            obtain ⟨w, hw, hp⟩ := hzip a pre i (List.mem_toFinset.mp hi)
            exact (harc (i, w) hp) ▸ Finset.single_le_sum
              (fun j hj ↦ (hxbin i (hCN hi) j (hCN hj)).nonneg) (List.mem_toFinset.mpr hw)
    linarith [hsubtour C hCN ⟨a, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩]

omit [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] in
private lemma sum_weight_ge_openRouteCost_of_chain {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {S₁ S₂ : Finset V} {x : V → V → ℝ} (hxbin : ∀ i ∈ S₁, ∀ j ∈ S₂, IsBinary (x i j))
    (dest : V) {u : List V} (hnd : (u ++ [dest]).Nodup)
    (hsub₁ : ∀ v ∈ u, v ∈ S₁) (hsub₂ : ∀ v ∈ u ++ [dest], v ∈ S₂)
    (harc : ∀ p ∈ (u ++ [dest]).zip (u ++ [dest]).tail, x p.1 p.2 = 1) :
    openRouteCost w dest u ≤ ∑ i ∈ S₁, ∑ j ∈ S₂, w i j * x i j := by
  classical
  rw [← sum_weight_pathArcInd_append_singleton_rect w dest hnd hsub₁ hsub₂]
  refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left ?_ (hw i j)
  rw [pathArcInd_apply]; split_ifs with hm
  · rw [harc (i, j) hm]
  · exact (hxbin i hi j hj).nonneg

omit [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] in
private lemma zip_append_singleton_pair {a b : V} : ∀ l : List V,
    ((l ++ [a]) ++ [b]).zip ((l ++ [a]) ++ [b]).tail =
      (l ++ [a]).zip (l ++ [a]).tail ++ [(a, b)]
  | [] => rfl | [_] => rfl
  | c :: d :: s => by
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons]
    exact congrArg ((c, d) :: ·) (zip_append_singleton_pair (d :: s))

omit [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] in
private lemma mem_zip_last_dest {depot dest : V} : ∀ {u : List V} (hu : u ≠ []),
    (u.getLast hu, dest) ∈ (depot :: (u ++ [dest])).zip (u ++ [dest])
  | [], hu => absurd rfl hu | [a], _ => by simp
  | a :: b :: r, _ => by
    simp only [List.getLast_cons (List.cons_ne_nil b r), List.cons_append, List.zip_cons_cons]
    exact List.mem_cons_of_mem _ (mem_zip_last_dest (depot := a) (List.cons_ne_nil b r))

omit [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] in
private lemma exists_succ_in_zip {depot dest : V} : ∀ {L : List V} {x : V}, x ∈ L →
    ∃ z ∈ L ++ [dest], (x, z) ∈ (depot :: (L ++ [dest])).zip (L ++ [dest])
  | [], _, hx => by cases hx
  | a :: r, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hxr
    · cases r with | nil => exact ⟨dest, by simp, by simp⟩ | cons b _ => exact ⟨b, by simp, by simp⟩
    · obtain ⟨z, hz, hp⟩ := exists_succ_in_zip (depot := a) (dest := dest) hxr
      exact ⟨z, List.mem_cons_of_mem a hz, List.mem_cons_of_mem _ hp⟩

omit [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] in
private lemma exists_pred_in_zip {depot dest : V} : ∀ {L : List V} {y : V}, y ∈ L →
    ∃ z ∈ depot :: L, (z, y) ∈ (depot :: (L ++ [dest])).zip (L ++ [dest])
  | [], _, hy => by cases hy
  | a :: r, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hyr
    · exact ⟨depot, by simp, by simp⟩
    · obtain ⟨z, hz, hp⟩ := exists_pred_in_zip (depot := a) (dest := dest) hyr
      exact ⟨z, List.mem_cons_of_mem depot hz, List.mem_cons_of_mem _ hp⟩

omit [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] in
private lemma exists_next_of_ne_getLast {depot dest : V} :
    ∀ {u : List V} (hu : u ≠ []) {i : V}, i ∈ u → i ≠ u.getLast hu →
      ∃ z ∈ u, (i, z) ∈ (depot :: (u ++ [dest])).zip (u ++ [dest])
  | [], hu, _, _, _ => absurd rfl hu
  | [_], _, _, hi, hne => absurd (List.mem_singleton.mp hi) hne
  | a :: b :: r, _, i, hi, hne => by
    rcases List.mem_cons.mp hi with rfl | hir
    · exact ⟨b, by simp, by simp⟩
    · obtain ⟨z, hz, hp⟩ := exists_next_of_ne_getLast (depot := a) (dest := dest)
        (List.cons_ne_nil b r) hir (by simpa [List.getLast_cons] using hne)
      exact ⟨z, List.mem_cons_of_mem a hz, List.mem_cons_of_mem _ hp⟩

omit [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)] in
private lemma chain_mem_of_closure {L : List V} {P : V → Prop}
    (hfwd : ∀ x y, (x, y) ∈ L.zip L.tail → P x → P y)
    (hbwd : ∀ x y, (x, y) ∈ L.zip L.tail → P y → P x)
    {a : V} (haL : a ∈ L) (hPa : P a) : ∀ y ∈ L, P y := by
  induction L generalizing a with
  | nil => cases haL
  | cons x_hd t ih => cases t with
    | nil => intro y hy; rw [List.mem_singleton.mp hy, ← List.mem_singleton.mp haL]; exact hPa
    | cons d r =>
      have hcd : (x_hd, d) ∈ (x_hd :: d :: r).zip (d :: r) := List.mem_cons_self ..
      have htail : ∀ {b}, b ∈ d :: r → P b → ∀ z ∈ d :: r, P z := fun hb hPb ↦
        ih (fun x w hp ↦ hfwd x w (List.mem_cons_of_mem _ hp))
          (fun x w hp ↦ hbwd x w (List.mem_cons_of_mem _ hp)) hb hPb
      have hPd : P d := by
        rcases List.mem_cons.mp haL with heq | har
        · exact hfwd x_hd d hcd (heq ▸ hPa)
        · exact htail har hPa d (List.mem_cons_self ..)
      have hPc : P x_hd := hbwd x_hd d hcd hPd
      intro y hy; rcases List.mem_cons.mp hy with rfl | hyr
      · exact hPc
      · exact htail (List.mem_cons_self ..) hPd y hyr

/-- **Single-bus path extraction**: in any feasible depot-to-school Section 3 ILP solution, if
bus `k` visits an intermediate vertex (`y v₀ k = 1`), then its visited set forms a simple pickup
path `u` from `depot` to `school` with `∑_{i ∈ N \ {school}} x i school k = 1`,
`openRouteCost roadTime school u + (u.map stopDelay).sum ≤ maxTravelTime`, and
`openRouteCost roadDist school u ≤ ∑_{i,j ∈ N} roadDist i j * x i j k`. -/
theorem extract_bus_simple_path [DecidableEq V]
    (h0d : inst.depot ≠ inst.school)
    {dv : SbrpIlpDecision V Student Bus AltMode} (hfeas : IsSbrpIlpFeasible inst hconn dv)
    (hno_in0 : ∀ i ∈ activeNodes inst, ∀ k : Bus, dv.x i inst.depot k = 0)
    (hno_outd : ∀ j ∈ activeNodes inst, ∀ k : Bus, dv.x inst.school j k = 0)
    (hno_dir : ∀ k : Bus, dv.x inst.depot inst.school k = 0)
    {k : Bus} {v₀ : V} (hv₀N : v₀ ∈ activeNodes inst) (hv₀0 : v₀ ≠ inst.depot)
    (hv₀d : v₀ ≠ inst.school) (hy₀ : dv.y v₀ k = 1) :
    ∃ u : List V, u ≠ [] ∧ u.Nodup ∧
      (∀ v ∈ u, v ∈ activeNodes inst ∧ v ≠ inst.depot ∧ v ≠ inst.school ∧ dv.y v k = 1) ∧
      (∀ v ∈ activeNodes inst, v ≠ inst.depot → v ≠ inst.school → dv.y v k = 1 → v ∈ u) ∧
      (∑ i ∈ activeNodes inst \ {inst.school}, dv.x i inst.school k = 1) ∧
      openRouteCost (inst.road.roadTime hconn) inst.school u +
        (u.map inst.stopDelay).sum ≤ inst.maxTravelTime ∧
      openRouteCost (inst.road.roadDist hconn) inst.school u ≤
        ∑ i ∈ activeNodes inst, ∑ j ∈ activeNodes inst,
          inst.road.roadDist hconn i j * dv.x i j k := by
  classical
  let N := activeNodes inst; have h0N := depot_mem_activeNodes inst
  have hdN := school_mem_activeNodes inst
  let vis : Finset V := N.filter fun i ↦ i ≠ inst.depot ∧ i ≠ inst.school ∧ dv.y i k = 1
  have hvis_sub : vis ⊆ N := Finset.filter_subset _ _
  have hvis_succ : ∀ i ∈ vis, ∃! j, j ∈ N ∧ dv.x i j k = 1 := fun i hi ↦ by
    obtain ⟨hiN, hi0, hid, hyi⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, hjN, hxj, hu⟩ := exists_unique_one_of_sum_binary_eq_one
      (fun j hj ↦ hfeas.x_binary hiN hj k) ((hfeas.flow_conservation hiN hi0 hid k).1.trans hyi)
    exact ⟨j, ⟨hjN, hxj⟩, fun j' ⟨h1, h2⟩ ↦ hu j' h1 h2⟩
  have hvis_pred : ∀ j ∈ vis, ∃! i, i ∈ N ∧ dv.x i j k = 1 := fun j hj ↦ by
    obtain ⟨hjN, hj0, hjd, hyj⟩ := Finset.mem_filter.mp hj
    obtain ⟨i, hiN, hxi, hu⟩ := exists_unique_one_of_sum_binary_eq_one
      (fun i hi ↦ hfeas.x_binary hi hjN k) ((hfeas.flow_conservation hjN hj0 hjd k).2.trans hyj)
    exact ⟨i, ⟨hiN, hxi⟩, fun i' ⟨h1, h2⟩ ↦ hu i' h1 h2⟩
  have hmem_out : ∀ {i j}, i ∈ N → j ∈ N → dv.x i j k = 1 → j ≠ inst.school → j ∈ vis :=
    fun {i j} hiN hjN hx hjd ↦ by
      have hj0 : j ≠ inst.depot := fun h ↦ by subst h; linarith [hno_in0 i hiN k]
      have hge : 1 ≤ dv.y j k := (hfeas.flow_conservation hjN hj0 hjd k).2 ▸ hx ▸
        Finset.single_le_sum (fun u hu ↦ (hfeas.x_binary hu hjN k).nonneg) hiN
      exact Finset.mem_filter.mpr ⟨hjN, hj0, hjd, (hfeas.y_binary hjN k).resolve_left
        fun h0 ↦ by linarith⟩
  have hmem_in : ∀ {i j}, i ∈ N → j ∈ N → dv.x i j k = 1 → i ≠ inst.depot → i ∈ vis :=
    fun {i j} hiN hjN hx hi0 ↦ by
      have hid : i ≠ inst.school := fun h ↦ by subst h; linarith [hno_outd j hjN k]
      have hge : 1 ≤ dv.y i k := (hfeas.flow_conservation hiN hi0 hid k).1 ▸ hx ▸
        Finset.single_le_sum (fun u hu ↦ (hfeas.x_binary hiN hu k).nonneg) hjN
      exact Finset.mem_filter.mpr ⟨hiN, hi0, hid, (hfeas.y_binary hiN k).resolve_left
        fun h0 ↦ by linarith⟩
  have hno_rep : ∀ L : List V, (∀ v ∈ L, v ∈ N) →
      (∀ p ∈ L.zip L.tail, dv.x p.1 p.2 k = 1) → L.Nodup := fun L ↦
    chain_no_repeat (fun i hi j hj ↦ hfeas.x_binary hi hj k)
      (fun Q hQ hQne ↦ hfeas.subtour_elim hQ hQne k)
  have hlen_le_vis : ∀ L : List V, L.Nodup → (∀ x ∈ L, x ∈ vis) → L.length ≤ vis.card :=
    fun L hnd hL ↦ List.toFinset_card_of_nodup hnd ▸
      Finset.card_le_card fun x hx ↦ hL x (List.mem_toFinset.mp hx)
  have htrace : ∀ v ∈ vis, ∃ w : List V, v ∈ w ∧ (∀ a ∈ w, a ∈ vis) ∧
      (inst.depot :: (w ++ [inst.school])).Nodup ∧
      ∀ p ∈ (inst.depot :: (w ++ [inst.school])).zip (w ++ [inst.school]),
        dv.x p.1 p.2 k = 1 := by
    intro v hv
    have hfwd : ∀ (m : ℕ) (a : V) (pre : List V), a ∈ vis → (∀ x ∈ pre, x ∈ vis) →
        (pre ++ [a]).Nodup → (∀ p ∈ (pre ++ [a]).zip (pre ++ [a]).tail, dv.x p.1 p.2 k = 1) →
        vis.card - pre.length ≤ m →
        ∃ suf : List V, (∀ x ∈ suf, x ∈ vis) ∧ (pre ++ a :: suf ++ [inst.school]).Nodup ∧
          ∀ p ∈ (pre ++ a :: suf ++ [inst.school]).zip (pre ++ a :: suf ++ [inst.school]).tail,
            dv.x p.1 p.2 k = 1 := by
      intro m; induction m with
      | zero =>
        intro a pre ha hpre hnd _ _; have hc := hlen_le_vis _ hnd fun x hx ↦ by
          rcases List.mem_append.mp hx with h | h; exacts [hpre x h, List.mem_singleton.mp h ▸ ha]
        simp at hc; omega
      | succ m ih =>
        intro a pre ha hpre hnd harc _; obtain ⟨b, ⟨hbN, hxb⟩, _⟩ := hvis_succ a ha
        have hstep : ∀ p ∈ ((pre ++ [a]) ++ [b]).zip ((pre ++ [a]) ++ [b]).tail,
            dv.x p.1 p.2 k = 1 := by
          rw [zip_append_singleton_pair]; intro p hp
          rcases List.mem_append.mp hp with h | h; exacts [harc p h, List.mem_singleton.mp h ▸ hxb]
        have hnd' := hno_rep _ (fun x hx ↦ by
          rcases List.mem_append.mp hx with h | h
          · rcases List.mem_append.mp h with h1 | h2
            exacts [hvis_sub (hpre x h1), List.mem_singleton.mp h2 ▸ hvis_sub ha]
          · exact List.mem_singleton.mp h ▸ hbN) hstep
        by_cases hbd : b = inst.school
        · subst hbd; exact ⟨[], fun _ h ↦ by simp at h, by simpa [List.append_assoc] using hnd',
            by simpa [List.append_assoc] using hstep⟩
        · have hbv := hmem_out (hvis_sub ha) hbN hxb hbd
          have hpre' : ∀ x ∈ pre ++ [a], x ∈ vis := fun x hx ↦ by
            rcases List.mem_append.mp hx with h | h; exacts [hpre x h, List.mem_singleton.mp h ▸ ha]
          obtain ⟨suf, hsuf, hndf, harcf⟩ := ih b (pre ++ [a]) hbv hpre' hnd' hstep (by simp; omega)
          exact ⟨b :: suf, fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | h; exacts [hbv, hsuf x h],
            by simpa [List.append_assoc] using hndf, by simpa [List.append_assoc] using harcf⟩
    have hbwd : ∀ (m : ℕ) (a : V) (suf : List V), a ∈ vis → (∀ x ∈ suf, x ∈ vis) →
        (a :: suf ++ [inst.school]).Nodup →
        (∀ p ∈ (a :: suf ++ [inst.school]).zip (suf ++ [inst.school]), dv.x p.1 p.2 k = 1) →
        vis.card - suf.length ≤ m →
        ∃ pre : List V, (∀ x ∈ pre, x ∈ vis) ∧
          (inst.depot :: (pre ++ a :: suf ++ [inst.school])).Nodup ∧
          ∀ p ∈ (inst.depot :: (pre ++ a :: suf ++ [inst.school])).zip
              (pre ++ a :: suf ++ [inst.school]), dv.x p.1 p.2 k = 1 := by
      intro m; induction m with
      | zero =>
        intro a suf ha hsuf hnd _ _
        have hc := hlen_le_vis _ (List.nodup_append.mp hnd).1 fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | h; exacts [ha, hsuf x h]
        simp at hc; omega
      | succ m ih =>
        intro a suf ha hsuf hnd harc _; obtain ⟨b, ⟨hbN, hxb⟩, _⟩ := hvis_pred a ha
        have hstep : ∀ p ∈ (b :: (a :: suf ++ [inst.school])).zip (a :: suf ++ [inst.school]),
            dv.x p.1 p.2 k = 1 := fun p hp ↦ by
          simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp'; exacts [hxb, harc p hp']
        have hnd' := hno_rep _ (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hbN
          · rcases List.mem_append.mp hx' with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | hs
              exacts [hvis_sub ha, hvis_sub (hsuf x hs)]
            · exact List.mem_singleton.mp h2 ▸ hdN) hstep
        by_cases hb0 : b = inst.depot
        · subst hb0; exact ⟨[], fun _ h ↦ by simp at h, hnd', hstep⟩
        · have hbv := hmem_in hbN (hvis_sub ha) hxb hb0
          have hsuf' : ∀ x ∈ a :: suf, x ∈ vis := fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | h; exacts [ha, hsuf x h]
          obtain ⟨pre, hpre, hndf, harcf⟩ := ih b (a :: suf) hbv hsuf' hnd' hstep (by simp; omega)
          exact ⟨pre ++ [b], fun x hx ↦ by
              rcases List.mem_append.mp hx with h | h
              exacts [hpre x h, List.mem_singleton.mp h ▸ hbv],
            by simpa [List.append_assoc] using hndf, by simpa [List.append_assoc] using harcf⟩
    obtain ⟨suf, hsuf, hnd_f, harc_f⟩ := hfwd vis.card v [] hv (fun _ h ↦ by simp at h)
      (List.nodup_singleton v) (by simp) (by simp)
    obtain ⟨pre, hpre, hnd_b, harc_b⟩ := hbwd vis.card v suf hv hsuf (by simpa using hnd_f)
      (by simpa using harc_f) (Nat.sub_le _ _)
    exact ⟨pre ++ v :: suf, by simp, fun x hx ↦ by
      rcases List.mem_append.mp hx with h | h
      · exact hpre x h
      · rcases List.mem_cons.mp h with rfl | hs; exacts [hv, hsuf x hs], hnd_b, harc_b⟩
  obtain ⟨u, hv₀u, hu_vis, hfull_nd, hfull_arc⟩ :=
    htrace v₀ (Finset.mem_filter.mpr ⟨hv₀N, hv₀0, hv₀d, hy₀⟩)
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hv₀u
  have hu_nd : u.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hfull_nd).2).1
  have hu_all : ∀ v ∈ vis, v ∈ u := fun v hv ↦ by_contra fun hnot ↦ by
    obtain ⟨w, hvw, hw_vis, hfull_nd', hfull_arc'⟩ := htrace v hv
    have hw_zip : ∀ {p}, p ∈ w.zip w.tail →
        p ∈ (inst.depot :: (w ++ [inst.school])).zip (w ++ [inst.school]) := fun {p} hp ↦ by
      have hsub_zip : (w.zip w.tail).Sublist
          ((inst.depot :: (w ++ [inst.school])).zip (w ++ [inst.school])) := by
        cases w with
        | nil => simp at hp
        | cons a r =>
          have h1 : ∀ (c : V) (l : List V), ((c :: l).zip l).Sublist
              (((c :: l) ++ [inst.school]).zip (l ++ [inst.school])) := by
            intro c l; induction l generalizing c with
            | nil => simp
            | cons b s ihr =>
              simp only [List.cons_append, List.zip_cons_cons]; exact (ihr b).cons_cons (c, b)
          exact (h1 a r).trans (List.sublist_cons_self _ _)
      exact hsub_zip.subset hp
    have hdisj_uw : ∀ x ∈ u, x ∉ w := fun a hau haw ↦ hnot <|
      chain_mem_of_closure (L := w) (P := (· ∈ u))
        (fun x y hxy hxu ↦ by
          have hyw : y ∈ w := List.tail_subset _ (List.of_mem_zip hxy).2
          obtain ⟨z, hz, hp⟩ := exists_succ_in_zip (depot := inst.depot) (dest := inst.school) hxu
          have hzN : z ∈ N := by
            rcases List.mem_append.mp hz with h | h
            exacts [hvis_sub (hu_vis z h), List.mem_singleton.mp h ▸ hdN]
          obtain ⟨_, _, huniq⟩ := hvis_succ x (hu_vis x hxu)
          have hyz : y = z := (huniq y ⟨hvis_sub (hw_vis y hyw),
            hfull_arc' (x, y) (hw_zip hxy)⟩).trans (huniq z ⟨hzN, hfull_arc (x, z) hp⟩).symm
          rcases List.mem_append.mp (hyz ▸ hz) with h | h
          exacts [h, absurd (List.mem_singleton.mp h) (Finset.mem_filter.mp (hw_vis y hyw)).2.2.1])
        (fun x y hxy hyu ↦ by
          have hxw : x ∈ w := (List.of_mem_zip hxy).1
          obtain ⟨z, hz, hp⟩ := exists_pred_in_zip (depot := inst.depot) (dest := inst.school) hyu
          have hzN : z ∈ N := by
            rcases List.mem_cons.mp hz with rfl | h; exacts [h0N, hvis_sub (hu_vis z h)]
          obtain ⟨_, _, huniq⟩ := hvis_pred y (hu_vis y hyu)
          have hxz : x = z := (huniq x ⟨hvis_sub (hw_vis x hxw),
            hfull_arc' (x, y) (hw_zip hxy)⟩).trans (huniq z ⟨hzN, hfull_arc (z, y) hp⟩).symm
          rcases List.mem_cons.mp (hxz ▸ hz) with h | h
          exacts [absurd h (Finset.mem_filter.mp (hw_vis x hxw)).2.1, h]) haw hau v hvw
    let Q : Finset V := ({inst.depot, inst.school} ∪ u.toFinset) ∪ w.toFinset
    have hQN : Q ⊆ N := fun x hx ↦ by
      simp only [Q, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        List.mem_toFinset] at hx
      rcases hx with ((rfl | rfl) | h) | h
      exacts [h0N, hdN, hvis_sub (hu_vis x h), hvis_sub (hw_vis x h)]
    have h0u : inst.depot ∉ u := fun h ↦ (Finset.mem_filter.mp (hu_vis _ h)).2.1 rfl
    have hdu : inst.school ∉ u := fun h ↦ (Finset.mem_filter.mp (hu_vis _ h)).2.2.1 rfl
    have h0w : inst.depot ∉ w := fun h ↦ (Finset.mem_filter.mp (hw_vis _ h)).2.1 rfl
    have hdw : inst.school ∉ w := fun h ↦ (Finset.mem_filter.mp (hw_vis _ h)).2.2.1 rfl
    have hcardQ : Q.card = 2 + u.length + w.length := by
      have hd1 : Disjoint ({inst.depot, inst.school} : Finset V) u.toFinset :=
        Finset.disjoint_left.mpr fun x hx hxu ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hs
          exacts [h0u (List.mem_toFinset.mp hxu),
            hdu (Finset.mem_singleton.mp hs ▸ List.mem_toFinset.mp hxu)]
      have hd2 : Disjoint ({inst.depot, inst.school} ∪ u.toFinset) w.toFinset :=
        Finset.disjoint_left.mpr fun x hx hxw ↦ by
          rcases Finset.mem_union.mp hx with h | h
          · rcases Finset.mem_insert.mp h with rfl | hs
            exacts [h0w (List.mem_toFinset.mp hxw),
              hdw (Finset.mem_singleton.mp hs ▸ List.mem_toFinset.mp hxw)]
          · exact hdisj_uw x (List.mem_toFinset.mp h) (List.mem_toFinset.mp hxw)
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_pair h0d, List.toFinset_card_of_nodup hu_nd,
        List.toFinset_card_of_nodup (List.nodup_append.mp (List.nodup_cons.mp hfull_nd').2).1]
    have hsum_path : ∀ L : List V, L.Nodup → (∀ x ∈ L, x ∈ Q) →
        ∑ i ∈ Q, ∑ j ∈ Q, pathArcInd L i j = ((L.length - 1 : ℕ) : ℝ) := fun L hLnd hLQ ↦ by
      have h1 : (∑ i ∈ Q, ∑ j ∈ Q, pathArcInd L i j) =
          ∑ i ∈ Q, if (by classical exact i ∈ L.dropLast) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by convert sum_pathArcInd_out hLnd hLQ i using 2
      have h2 : (∑ i ∈ Q, if (by classical exact i ∈ L.dropLast) then (1 : ℝ) else 0) =
          ∑ i ∈ L.dropLast.toFinset, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext x; simp only [Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hLQ x (List.dropLast_subset _ h), h⟩⟩) fun _ _ ↦ rfl
      rw [h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one,
        List.toFinset_card_of_nodup (hLnd.sublist (List.dropLast_sublist L)), List.length_dropLast]
    have hle_sum : (∑ i ∈ Q, ∑ j ∈ Q, pathArcInd (inst.depot :: (u ++ [inst.school])) i j) +
        (∑ i ∈ Q, ∑ j ∈ Q, pathArcInd (inst.depot :: (w ++ [inst.school])) i j) ≤
        ∑ i ∈ Q, ∑ j ∈ Q, dv.x i j k := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
      rw [pathArcInd_apply, pathArcInd_apply]; split_ifs with h1 h2 h2
      · exfalso; rcases List.mem_cons.mp (List.of_mem_zip h1).1 with rfl | hi1'
        · rcases List.mem_append.mp (List.of_mem_zip h1).2 with hju | hjd
          · rcases List.mem_append.mp (List.of_mem_zip h2).2 with hjw | hjd'
            exacts [hdisj_uw j hju hjw, hdu (List.mem_singleton.mp hjd' ▸ hju)]
          · have hjs := List.mem_singleton.mp hjd; subst hjs
            linarith [hno_dir k, hfull_arc (inst.depot, inst.school) h1]
        · rcases List.mem_append.mp hi1' with hiu | hid
          · rcases List.mem_cons.mp (List.of_mem_zip h2).1 with rfl | hi2'
            · exact h0u hiu
            · rcases List.mem_append.mp hi2' with hiw | hid'
              exacts [hdisj_uw i hiu hiw, hdu (List.mem_singleton.mp hid' ▸ hiu)]
          · have his := List.mem_singleton.mp hid; subst his
            linarith [hno_outd j (hQN hj) k, hfull_arc (inst.school, j) h1]
      · rw [hfull_arc (i, j) h1, add_zero]
      · rw [hfull_arc' (i, j) h2, zero_add]
      · rw [add_zero]; exact (hfeas.x_binary (hQN hi) (hQN hj) k).nonneg
    have hmemQ : ∀ L : List V, (∀ a ∈ L, a ∈ vis) → (∀ a ∈ L, a ∈ u ∨ a ∈ w) →
        ∀ x ∈ inst.depot :: (L ++ [inst.school]), x ∈ Q := fun L _ hL x hx ↦ by
      simp only [Q, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact .inl (.inl (.inl rfl))
      · rcases List.mem_append.mp hx' with h | h
        · rcases hL x h with hu' | hw'; exacts [.inl (.inr hu'), .inr hw']
        · rw [List.mem_singleton.mp h]; exact .inl (.inl (.inr rfl))
    have hsum1 := hsum_path _ hfull_nd (hmemQ u hu_vis fun _ h ↦ .inl h)
    have hsum2 := hsum_path _ hfull_nd' (hmemQ w hw_vis fun _ h ↦ .inr h)
    rw [hsum1, hsum2] at hle_sum
    have hsub_elim := hfeas.subtour_elim hQN ⟨inst.depot, by simp [Q]⟩ k
    simp only [List.length_cons, List.length_append, Nat.add_sub_cancel] at hle_sum
    have hcast : (Q.card : ℝ) = ((u.length + 1 : ℕ) : ℝ) + ((w.length + 1 : ℕ) : ℝ) := by
      rw [hcardQ]; push_cast; ring
    change ((u.length + [inst.school].length : ℕ) : ℝ) +
        ((w.length + [inst.school].length : ℕ) : ℝ) ≤ _ at hle_sum
    simp only [List.length_singleton] at hle_sum; linarith
  have hschool_in_eq : ∑ i ∈ N \ {inst.school}, dv.x i inst.school k = 1 := by
    have hlast_vis := hu_vis _ (List.getLast_mem hu_ne)
    have hlast_mem : u.getLast hu_ne ∈ N \ {inst.school} := Finset.mem_sdiff.mpr
      ⟨hvis_sub hlast_vis, Finset.notMem_singleton.mpr (Finset.mem_filter.mp hlast_vis).2.2.1⟩
    rw [Finset.sum_eq_single (u.getLast hu_ne) (fun i hi hne ↦ by
      have hiN := (Finset.mem_sdiff.mp hi).1
      refine (hfeas.x_binary hiN hdN k).resolve_right fun h1 ↦ ?_
      have hi0 : i ≠ inst.depot := fun h ↦ by subst h; linarith [hno_dir k]
      have hivis := hmem_in hiN hdN h1 hi0
      obtain ⟨z, hzu, hp⟩ := exists_next_of_ne_getLast (depot := inst.depot) (dest := inst.school)
        hu_ne (hu_all i hivis) hne
      obtain ⟨_, _, hz⟩ := hvis_succ i hivis
      have heq : inst.school = z := (hz inst.school ⟨hdN, h1⟩).trans
        (hz z ⟨hvis_sub (hu_vis z hzu), hfull_arc (i, z) hp⟩).symm
      exact (Finset.mem_filter.mp (hu_vis z hzu)).2.2.1 heq.symm)
      fun h ↦ absurd hlast_mem h, hfull_arc _ (mem_zip_last_dest hu_ne)]
  have hnd_us : (u ++ [inst.school]).Nodup := (List.nodup_cons.mp hfull_nd).2
  have harc_us : ∀ p ∈ (u ++ [inst.school]).zip (u ++ [inst.school]).tail, dv.x p.1 p.2 k = 1 :=
    fun p hp ↦ hfull_arc p (by
      cases u with | nil => exact absurd rfl hu_ne | cons _ _ => exact List.mem_cons_of_mem _ hp)
  have htime_le : openRouteCost (inst.road.roadTime hconn) inst.school u +
      (u.map inst.stopDelay).sum ≤ inst.maxTravelTime := by
    rw [← openRouteCost_add_left]
    exact (sum_weight_ge_openRouteCost_of_chain
      (w := fun i j ↦ inst.road.roadTime hconn i j + inst.stopDelay i)
      (fun i j ↦ add_nonneg (inst.road.roadTime_nonneg hconn i j) (inst.stopDelay_nonneg i))
      (fun i hi j hj ↦ hfeas.x_binary (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1 k)
      inst.school hnd_us
      (fun v hv ↦ by
        have hvv := Finset.mem_filter.mp (hu_vis v hv)
        exact Finset.mem_sdiff.mpr ⟨hvv.1, by simp [hvv.2.1, hvv.2.2.1]⟩)
      (fun v hv ↦ by
        rcases List.mem_append.mp hv with h | h
        · have hvv := Finset.mem_filter.mp (hu_vis v h)
          exact Finset.mem_sdiff.mpr ⟨hvv.1, Finset.notMem_singleton.mpr hvv.2.1⟩
        · exact List.mem_singleton.mp h ▸
            Finset.mem_sdiff.mpr ⟨hdN, Finset.notMem_singleton.mpr h0d.symm⟩)
      harc_us).trans (hfeas.max_travel_time k)
  have hdist_le : openRouteCost (inst.road.roadDist hconn) inst.school u ≤
      ∑ i ∈ N, ∑ j ∈ N, inst.road.roadDist hconn i j * dv.x i j k :=
    sum_weight_ge_openRouteCost_of_chain (inst.road.roadDist_nonneg hconn)
      (fun i hi j hj ↦ hfeas.x_binary hi hj k) inst.school hnd_us
      (fun v hv ↦ hvis_sub (hu_vis v hv))
      (fun v hv ↦ by
        rcases List.mem_append.mp hv with h | h
        exacts [hvis_sub (hu_vis v h), List.mem_singleton.mp h ▸ hdN]) harc_us
  exact ⟨u, hu_ne, hu_nd, fun v hv ↦ Finset.mem_filter.mp (hu_vis v hv),
    fun v hvN hv0 hvd hyv ↦ hu_all v (Finset.mem_filter.mpr ⟨hvN, hv0, hvd, hyv⟩),
    hschool_in_eq, htime_le, hdist_le⟩

end PathExtraction

end Papers.arxiv_2009_13468
