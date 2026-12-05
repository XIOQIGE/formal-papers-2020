module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Haase, Jakub Różycki, "On the Expressiveness of Büchi Arithmetic", arXiv:2010.12892
(v3), https://arxiv.org/abs/2010.12892. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2010_12892.AutomatonCounting
public import Papers.arxiv_2010_12892.BuchiSyntax
public import Papers.arxiv_2010_12892.FormulaToSystem
public import Papers.arxiv_2010_12892.SigmaTwoCompleteness

import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Inexpressiveness of Existential Büchi Arithmetic

Formalizes the second half of Section 3 (Theorem 1 `thm:main`, Lemma 5 `lem:eqv-growth`,
Corollary 1 `cor:eba-density`, and Corollary 2 `cor:eba-definability`, lines 505–510 and
736–835 of `main.tex`, `arXiv:2010.12892v3`) of Haase and Różycki (2021):
- Path-cycle decomposition in finite `PartialDFA`s (`exists_padded_path_loop_decomp`) and the
  growth dichotomy `valDFA_proj_growth_dichotomy` (Lemma 5 `lem:eqv-growth`) for projections
  $\pi_x(L(A(S_V)))$ of linear-valuation automata.
- Density dichotomy `sigmaOneBA_density_dichotomy` (Corollary 1 `cor:eba-density`) for unary
  $\Sigma_1$-definable sets $M \in \Sigma_1\text{-}\mathbf{BA}_p$: either $d_M(n) \ge c \cdot p^n$
  for infinitely many $n$, or $d_M(n) = O(n^c)$.
- Intermediate-growth non-definability criterion `not_mem_sigmaOneBA_of_intermediate_growth`
  (Corollary 2 `cor:eba-definability`).
- Witness language $(10 \mid 01)^*$ (`TwoPairsAltWord` / `twoPairsAltLang`), proof that its
  base-$p$ value set $M_p = \llbracket (10 \mid 01)^* \rrbracket_p$ is $p$-recognizable (hence in
  $\mathbf{BA}_p$) with $d_{M_p}(n) \le 2^{n/2}$ and $d_{M_p}(2k + 1) = 2^k$, and Theorem 1
  `sigmaOneBA_ne_BA` (`thm:main`): $\Sigma_1\text{-}\mathbf{BA}_p \ne \mathbf{BA}_p$
  for every $p \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2010_12892

open Finset Polynomial

/-! ### 1. Path-Cycle Decomposition and Growth Dichotomy (Lemma 5 `lem:eqv-growth`) -/

/-- A state `q` of a `PartialDFA` is live if it is reachable from `start` and can reach an
accepting state. -/
def PartialDFA.IsLive {Q Alpha : Type*} (A : PartialDFA Q Alpha) (q : Q) : Prop :=
  (∃ u : List Alpha, A.Reaches A.start u q) ∧
    (∃ (v : List Alpha) (qf : Q), qf ∈ A.accept ∧ A.Reaches q v qf)

private lemma reaches_take_of_reaches {Q Alpha : Type*} (A : PartialDFA Q Alpha) :
    ∀ {q r : Q} {w : List Alpha}, A.Reaches q w r → ∀ k ≤ w.length,
      ∃ s : Q, A.Reaches q (w.take k) s ∧ A.Reaches s (w.drop k) r
  | q, _, _, h, 0, _ => ⟨q, rfl, h⟩
  | _, _, [], _, k + 1, hk => by simp at hk
  | _, _, _ :: _, ⟨_, hs, hr⟩, k + 1, hk => by
    obtain ⟨t, ht1, ht2⟩ := reaches_take_of_reaches A hr k (Nat.succ_le_succ_iff.mp hk)
    exact ⟨t, ⟨_, hs, ht1⟩, ht2⟩

private lemma exists_padded_path_loop_decomp {Q Alpha : Type*} [Fintype Q]
    (A : PartialDFA Q Alpha) {w : List Alpha} (hw : w ∈ A.accepts) :
    ∃ (states : Fin (Fintype.card Q) → Q)
      (uSegs : Fin (Fintype.card Q + 1) → List Alpha)
      (vSegs : Fin (Fintype.card Q) → List Alpha),
      w = uSegs 0 ++ (List.ofFn fun i : Fin (Fintype.card Q) ↦ vSegs i ++ uSegs i.succ).flatten ∧
      (∀ i : Fin (Fintype.card Q + 1), (uSegs i).length ≤ Fintype.card Q) ∧
      (∀ i : Fin (Fintype.card Q),
        A.IsLive (states i) ∧ A.Reaches (states i) (vSegs i) (states i)) := by
  classical
  let N := Fintype.card Q
  obtain ⟨qf, hqf, hreach0⟩ := hw
  have haux : ∀ (K : ℕ) (q : Q) (uPref : List Alpha) (wRem : List Alpha),
      A.Reaches A.start uPref q → A.Reaches q wRem qf →
      {s : Q | ∃ a b : List Alpha,
        a ≠ [] ∧ wRem = a ++ b ∧ A.Reaches q a s ∧ A.Reaches s b qf}.ncard ≤ K →
      ∃ (k : ℕ) (hk : k ≤ K) (states : Fin k → Q) (uSegs : Fin (k + 1) → List Alpha)
        (vSegs : Fin k → List Alpha),
        wRem = uSegs 0 ++ (List.ofFn fun i : Fin k ↦ vSegs i ++ uSegs i.succ).flatten ∧
        (∀ i : Fin (k + 1), (uSegs i).length ≤ N) ∧
        (∀ i : Fin k, A.IsLive (states i) ∧ A.Reaches (states i) (vSegs i) (states i)) := by
    intro K; induction K with
    | zero =>
      intro q uPref wRem hpref hrem hcard
      by_cases hlen0 : wRem.length = 0
      · have hnil : wRem = [] := List.length_eq_zero_iff.mp hlen0
        subst hnil
        refine ⟨0, le_rfl, Fin.elim0, fun _ ↦ [], Fin.elim0, ?_, ?_, ?_⟩
        · simp
        · intro i; fin_cases i; simp
        · intro i; exact Fin.elim0 i
      · have hpos_len : 0 < wRem.length := Nat.pos_of_ne_zero hlen0
        obtain ⟨s1, hs1, hr1⟩ := reaches_take_of_reaches A hrem 1 hpos_len
        have hne_take : wRem.take 1 ≠ [] := by
          intro h0; have h1 := congrArg List.length h0
          rw [List.length_take, List.length_nil] at h1; omega
        have hmem : s1 ∈ {s : Q | ∃ a b : List Alpha,
            a ≠ [] ∧ wRem = a ++ b ∧ A.Reaches q a s ∧ A.Reaches s b qf} :=
          ⟨wRem.take 1, wRem.drop 1, hne_take, (List.take_append_drop 1 wRem).symm, hs1, hr1⟩
        have hpos : 0 < {s : Q | ∃ a b : List Alpha,
            a ≠ [] ∧ wRem = a ++ b ∧ A.Reaches q a s ∧ A.Reaches s b qf}.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨s1, hmem⟩
        omega
    | succ K ih =>
      intro q uPref wRem hpref hrem hcard
      by_cases hshort : wRem.length ≤ N
      · refine ⟨0, Nat.zero_le _, Fin.elim0, fun _ ↦ wRem, Fin.elim0, ?_, ?_, ?_⟩
        · simp
        · intro i; fin_cases i; exact hshort
        · intro i; exact Fin.elim0 i
      · rw [not_le] at hshort
        have hstep_pos : ∀ idx : Fin (N + 1),
            ∃ s : Q, A.Reaches q (wRem.take idx.val) s ∧ A.Reaches s (wRem.drop idx.val) qf :=
          fun idx ↦ reaches_take_of_reaches A hrem idx.val (by omega)
        let fState : Fin (N + 1) → Q := fun idx ↦ (hstep_pos idx).choose
        have hf_spec : ∀ idx : Fin (N + 1),
            A.Reaches q (wRem.take idx.val) (fState idx) ∧
              A.Reaches (fState idx) (wRem.drop idx.val) qf :=
          fun idx ↦ (hstep_pos idx).choose_spec
        have hcard_lt : Fintype.card Q < Fintype.card (Fin (N + 1)) := by simp [N]
        obtain ⟨i₁, i₂, hne, heq_s⟩ := Fintype.exists_ne_map_eq_of_card_lt fState hcard_lt
        let i₀ : Fin (N + 1) := if i₁.val < i₂.val then i₁ else i₂
        have hi₀_lt : ∃ j : Fin (N + 1), i₀.val < j.val ∧ fState j = fState i₀ := by
          dsimp only [i₀]; split_ifs with hlt
          · exact ⟨i₂, hlt, heq_s.symm⟩
          · have hgt : i₂.val < i₁.val := by
              have : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hne; omega
            exact ⟨i₁, hgt, heq_s⟩
        let s : Q := fState i₀
        let validJ : Finset (Fin (wRem.length + 1)) :=
          Finset.univ.filter fun j : Fin (wRem.length + 1) ↦
            A.Reaches q (wRem.take j.val) s ∧ A.Reaches s (wRem.drop j.val) qf
        obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := hi₀_lt
        have hj₀_mem : (⟨j₀.val, by omega⟩ : Fin (wRem.length + 1)) ∈ validJ := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have hsp := hf_spec j₀; rwa [hj₀_eq] at hsp
        obtain ⟨jMax, hjMax_mem, hjMax_max⟩ :=
          Finset.exists_max_image validJ (fun j : Fin (wRem.length + 1) ↦ j.val) ⟨_, hj₀_mem⟩
        rw [Finset.mem_filter] at hjMax_mem
        obtain ⟨_, hjMax_r1, hjMax_r2⟩ := hjMax_mem
        have hi₀_le_jMax : i₀.val < jMax.val := by
          have := hjMax_max ⟨j₀.val, by omega⟩ hj₀_mem; dsimp only at this; omega
        let u₀ : List Alpha := wRem.take i₀.val
        let v₀ : List Alpha := (wRem.drop i₀.val).take (jMax.val - i₀.val)
        let wNext : List Alpha := wRem.drop jMax.val
        have hu₀_len : u₀.length ≤ N := by dsimp only [u₀]; rw [List.length_take]; omega
        have h1 : wRem.take jMax.val =
            wRem.take i₀.val ++ (wRem.drop i₀.val).take (jMax.val - i₀.val) := by
          rw [← List.take_append_drop i₀.val (wRem.take jMax.val), List.take_take,
            Nat.min_eq_left (Nat.le_of_lt hi₀_le_jMax), List.drop_take]
        have hw_split : wRem = u₀ ++ v₀ ++ wNext := by
          dsimp only [u₀, v₀, wNext]; rw [← h1, List.take_append_drop]
        have hu₀_r : A.Reaches q u₀ s := (hf_spec i₀).1
        have hv₀_r : A.Reaches s v₀ s := by
          obtain ⟨t, ht1, _⟩ := reaches_take_of_reaches A (hf_spec i₀).2 (jMax.val - i₀.val)
            (by rw [List.length_drop]; omega)
          have hr_t : A.Reaches q (wRem.take jMax.val) t := by
            rw [h1]; exact (A.reaches_append _ _ _ _).mpr ⟨s, hu₀_r, ht1⟩
          have ht_eq : t = s := A.reaches_unique hr_t hjMax_r1
          subst ht_eq; exact ht1
        have hs_live : A.IsLive s :=
          ⟨⟨uPref ++ u₀, (A.reaches_append _ _ _ _).mpr ⟨q, hpref, hu₀_r⟩⟩,
            ⟨wNext, qf, hqf, hjMax_r2⟩⟩
        let S_all : Set Q :=
          {t : Q | ∃ a b : List Alpha,
            a ≠ [] ∧ wRem = a ++ b ∧ A.Reaches q a t ∧ A.Reaches t b qf}
        let S_next : Set Q :=
          {t : Q | ∃ a b : List Alpha,
            a ≠ [] ∧ wNext = a ++ b ∧ A.Reaches s a t ∧ A.Reaches t b qf}
        have hs_in_all : s ∈ S_all := by
          refine ⟨u₀ ++ v₀, wNext, ?_, hw_split,
            (A.reaches_append _ _ _ _).mpr ⟨s, hu₀_r, hv₀_r⟩, hjMax_r2⟩
          intro hnil; have := congrArg List.length hnil; dsimp only [u₀, v₀] at this
          rw [List.length_append, List.length_take, List.length_take, List.length_drop,
            List.length_nil] at this; omega
        have hsub_next : S_next ⊆ S_all \ {s} := by
          rintro t ⟨a, b, ha_ne, hwNext_eq, ha_r, hb_r⟩
          refine ⟨⟨u₀ ++ v₀ ++ a, b, ?_, ?_, ?_, hb_r⟩, ?_⟩
          · intro hnil; simp [ha_ne] at hnil
          · rw [hw_split, hwNext_eq]; simp only [List.append_assoc]
          · exact (A.reaches_append _ _ _ _).mpr
              ⟨s, (A.reaches_append _ _ _ _).mpr ⟨s, hu₀_r, hv₀_r⟩, ha_r⟩
          · rintro rfl
            have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
            have htot_len : jMax.val + a.length ≤ wRem.length := by
              have := congrArg List.length hwNext_eq; dsimp only [wNext] at this
              rw [List.length_drop, List.length_append] at this; omega
            have htake_j' : wRem.take (jMax.val + a.length) = wRem.take jMax.val ++ a := by
              rw [List.take_add]; congr 1
              have hdrop_eq : wRem.drop jMax.val = a ++ b := hwNext_eq
              rw [hdrop_eq, List.take_left]
            have hdrop_j' : wRem.drop (jMax.val + a.length) = b := by
              rw [← List.drop_drop]
              have hdrop_eq : wRem.drop jMax.val = a ++ b := hwNext_eq
              rw [hdrop_eq, List.drop_left]
            have hj'_mem : (⟨jMax.val + a.length, by omega⟩ : Fin (wRem.length + 1)) ∈ validJ := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · rw [htake_j']; exact (A.reaches_append _ _ _ _).mpr ⟨s, hjMax_r1, ha_r⟩
              · rw [hdrop_j']; exact hb_r
            have hle_max := hjMax_max ⟨jMax.val + a.length, by omega⟩ hj'_mem
            dsimp only at hle_max; omega
        have hcard_next : S_next.ncard ≤ K := by
          have hcard' : S_all.ncard ≤ K + 1 := hcard
          have h1 : S_next.ncard ≤ (S_all \ {s}).ncard :=
            Set.ncard_le_ncard hsub_next (Set.toFinite _)
          have h2 : (S_all \ {s}).ncard + 1 = S_all.ncard := by
            rw [Set.ncard_sdiff_singleton_add_one hs_in_all (Set.toFinite _)]
          omega
        obtain ⟨k, hk, states', uSegs', vSegs', hwNext_decomp, hu_lens', hv_loops'⟩ :=
          ih s (uPref ++ u₀ ++ v₀) wNext
            ((A.reaches_append _ _ _ _).mpr ⟨s,
              (A.reaches_append _ _ _ _).mpr ⟨q, hpref, hu₀_r⟩, hv₀_r⟩)
            hjMax_r2 hcard_next
        refine ⟨k + 1, Nat.succ_le_succ hk,
          Fin.cons s states', Fin.cons u₀ uSegs', Fin.cons v₀ vSegs', ?_, ?_, ?_⟩
        · rw [hw_split, hwNext_decomp, List.ofFn_succ]; simp [List.append_assoc]
        · intro i; refine Fin.cases hu₀_len (fun j ↦ hu_lens' j) i
        · intro i; refine Fin.cases ⟨hs_live, hv₀_r⟩ (fun j ↦ hv_loops' j) i
  have hcard0 : {s : Q | ∃ a b : List Alpha,
      a ≠ [] ∧ w = a ++ b ∧ A.Reaches A.start a s ∧ A.Reaches s b qf}.ncard ≤ N := by
    calc _ ≤ (Set.univ : Set Q).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = N := by simp [N]
  obtain ⟨k, hk, states, uSegs, vSegs, hw_decomp, hu_lens, hv_loops⟩ :=
    haux N A.start [] w rfl hreach0 hcard0
  have hpadded : ∀ (m k : ℕ) (states : Fin k → Q) (uSegs : Fin (k + 1) → List Alpha)
      (vSegs : Fin k → List Alpha),
      w = uSegs 0 ++ (List.ofFn fun i : Fin k ↦ vSegs i ++ uSegs i.succ).flatten →
      (∀ i : Fin (k + 1), (uSegs i).length ≤ N) →
      (∀ i : Fin k, A.IsLive (states i) ∧ A.Reaches (states i) (vSegs i) (states i)) →
      k + m = N →
      ∃ (statesP : Fin N → Q) (uSegsP : Fin (N + 1) → List Alpha) (vSegsP : Fin N → List Alpha),
        w = uSegsP 0 ++ (List.ofFn fun i : Fin N ↦ vSegsP i ++ uSegsP i.succ).flatten ∧
        (∀ i : Fin (N + 1), (uSegsP i).length ≤ N) ∧
        (∀ i : Fin N, A.IsLive (statesP i) ∧ A.Reaches (statesP i) (vSegsP i) (statesP i)) := by
    intro m; induction m with
    | zero =>
      intro k states uSegs vSegs hw_d hu_l hv_l hm
      subst hm; exact ⟨states, uSegs, vSegs, hw_d, hu_l, hv_l⟩
    | succ m ihm =>
      intro k states uSegs vSegs hw_d hu_l hv_l hm
      have hk1 : (k + 1) + m = N := by omega
      have hlive0 : A.IsLive A.start := ⟨⟨[], rfl⟩, ⟨w, qf, hqf, hreach0⟩⟩
      refine ihm (k + 1) (Fin.snoc states A.start) (Fin.snoc uSegs [])
        (Fin.snoc vSegs []) ?_ ?_ ?_ hk1
      · rw [hw_d, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
          List.flatten_singleton, @Fin.snoc_last k (fun _ ↦ List Alpha) [] vSegs,
          Fin.succ_last, @Fin.snoc_last (k + 1) (fun _ ↦ List Alpha) [] uSegs,
          List.nil_append, List.append_nil]
        congr 3; funext i
        rw [@Fin.snoc_castSucc k (fun _ ↦ List Alpha) [] vSegs i]; congr 1
        exact (@Fin.snoc_castSucc (k + 1) (fun _ ↦ List Alpha) [] uSegs i.succ).symm
      · intro i; refine Fin.lastCases ?_ (fun j ↦ by simpa using hu_l j) i; simp
      · intro i; refine Fin.lastCases ?_ (fun j ↦ by simpa using hv_l j) i
        simp only [Fin.snoc_last]; exact ⟨hlive0, rfl⟩
  exact hpadded (N - k) k states uSegs vSegs hw_decomp hu_lens hv_loops (Nat.add_sub_of_le hk)

@[instance_reducible]
private noncomputable def fintypeBoundedLinearState {m d : ℕ}
    (S : LinearDiophantineSystem m d) : Fintype (BoundedLinearState S) := by
  classical
  let box := Fin m → Set.Icc (-(S.matOneInfNorm + S.rhsInfNorm : ℤ))
    (S.matOneInfNorm + S.rhsInfNorm : ℤ)
  exact Fintype.ofEquiv box
    { toFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i ↦ by
        obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (g i).2
        change (g i).1.natAbs ≤ S.matOneInfNorm + S.rhsInfNorm; omega⟩
      invFun := fun q i ↦ ⟨q.1 i, Set.mem_Icc.mpr (by have := q.2 i; omega)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma finite_setOf_length_eq {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (P : List (Fin p) → Prop) :
    {u : List (Fin p) | P u ∧ u.length = k}.Finite := by
  have himg : evalWordMSD p '' {u : List (Fin p) | P u ∧ u.length = k} ⊆
      (Finset.range (p ^ k) : Set ℕ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range]; exact hu.2 ▸ evalWordMSD_lt_pow hp u
  exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset himg)
    fun u₁ hu₁ u₂ hu₂ h ↦ evalWordMSD_injective_of_length_eq hp (hu₁.2.trans hu₂.2.symm) h

private lemma rat_le_natAbs_num (q : ℚ) : q ≤ (q.num.natAbs : ℚ) := by
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
  calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ ≤ |(q.num : ℚ)| / (q.den : ℚ) := div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
    _ ≤ |(q.num : ℚ)| := div_le_self (abs_nonneg _) hden
    _ = (q.num.natAbs : ℚ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma ncard_iUnion_fin_le (m : ℕ) (g : Fin m → Set ℕ) :
    (⋃ r : Fin m, g r).ncard ≤ ∑ r : Fin m, (g r).ncard := by
  have haux : ∀ s : Finset (Fin m), (⋃ r ∈ s, g r).ncard ≤ ∑ r ∈ s, (g r).ncard := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  simpa using haux Finset.univ

/-- Projection language $\pi_{j_x}(L(A(S_V)))$ of words in $\Sigma_p^*$ obtained by projecting
accepting runs of `S.toDFA p` onto variable `jx : Fin d`. -/
def SystemEqVal.projVarLang {m d ℓ : ℕ} (S : SystemEqVal m d ℓ) (p : ℕ) (jx : Fin d) :
    Language (Fin p) :=
  {u : List (Fin p) | ∃ w ∈ (S.toDFA p).accepts, w.map (· jx) = u}

private lemma langSliceCount_proj_le_of_live_bound {p : ℕ} (hp : 2 ≤ p) {m d ℓ : ℕ}
    (S : SystemEqVal m d ℓ) (jx : Fin d) {B : ℕ}
    (hB : ∀ q : BoundedLinearState S.sys × (Fin ℓ → Fin 2),
      (S.toDFA p).IsLive q → ∀ n : ℕ, cycleProjCount (S.toDFA p) q jx n ≤ B) :
    ∃ (c C : ℕ), ∀ n : ℕ, langSliceCount (S.projVarLang p jx) n ≤ C * (n + 1) ^ c := by
  classical
  let Q := BoundedLinearState S.sys × (Fin ℓ → Fin 2)
  have _ : Fintype (BoundedLinearState S.sys) := fintypeBoundedLinearState S.sys
  let A : PartialDFA Q (Fin d → Fin p) := S.toDFA p
  let N := Fintype.card Q
  let ShortWord := {u : List (Fin d → Fin p) // u.length ≤ N}
  have _ : Fintype ShortWord := by
    let emb : ShortWord → Σ k : Fin (N + 1), (Fin k.val → Fin d → Fin p) :=
      fun u ↦ ⟨⟨u.1.length, Nat.lt_succ_of_le u.2⟩, fun i ↦ u.1[i.val]⟩
    refine Fintype.ofInjective emb fun u₁ u₂ heq ↦ ?_
    have hlen : u₁.1.length = u₂.1.length := Fin.mk.inj (congrArg Sigma.fst heq)
    apply Subtype.ext
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    have hfun : HEq (fun i : Fin u₁.1.length ↦ u₁.1[i.val])
        (fun i : Fin u₂.1.length ↦ u₂.1[i.val]) := (Sigma.mk.inj_iff.mp heq).2
    have happ : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) {f₁ : Fin m₁ → Fin d → Fin p}
        {f₂ : Fin m₂ → Fin d → Fin p}, HEq f₁ f₂ →
        ∀ (i : ℕ) (h₁ : i < m₁) (h₂ : i < m₂), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩ := by
      rintro m₁ _ rfl f₁ f₂ hf i h₁ h₂; cases eq_of_heq hf; rfl
    exact happ hlen hfun i hi1 hi2
  let C_base : ℕ := Fintype.card Q ^ N * Fintype.card ShortWord ^ (N + 1)
  refine ⟨N, C_base * (B + 1) ^ N, fun n ↦ ?_⟩
  let Target := {x : List (Fin p) | x.length = n ∧ x ∈ S.projVarLang p jx}
  let Param := (Fin N → Q) × (Fin (N + 1) → ShortWord) × (Fin N → Fin (n + 1)) ×
    (Fin N → Fin (B + 1))
  have hfiber : ∀ (q : Q) (len : Fin (n + 1)),
      ∃ f_loop : Fin (B + 1) → List (Fin p),
        ∀ x : List (Fin p),
          (x.length = len.val ∧ A.IsLive q ∧
            ∃ v : List (Fin d → Fin p), v.length = len.val ∧
              A.Reaches q v q ∧ v.map (· jx) = x) →
          ∃ b : Fin (B + 1), f_loop b = x := by
    intro q len
    let Vset : Set (List (Fin p)) :=
      {x : List (Fin p) | ∃ v : List (Fin d → Fin p),
        v.length = len.val ∧ A.Reaches q v q ∧ v.map (· jx) = x}
    have hVfin : Vset.Finite := by
      have himg : evalWordMSD p '' Vset ⊆ (Finset.range (p ^ len.val) : Set ℕ) := by
        rintro _ ⟨x, ⟨v, hlen, _, rfl⟩, rfl⟩
        rw [Finset.mem_coe, Finset.mem_range]
        simpa [hlen] using evalWordMSD_lt_pow hp (v.map (· jx))
      exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset himg)
        fun x₁ hx₁ x₂ hx₂ heq ↦ by
          obtain ⟨v₁, hl1, _, rfl⟩ := hx₁; obtain ⟨v₂, hl2, _, rfl⟩ := hx₂
          exact evalWordMSD_injective_of_length_eq hp (by simp [hl1, hl2]) heq
    by_cases hlive : A.IsLive q
    · have hVft : Fintype Vset := hVfin.fintype
      have hcard_le : @Fintype.card Vset hVft ≤ B := by
        rw [← @Nat.card_eq_fintype_card Vset hVft]; exact hB q hlive len.val
      have hcard_lt : @Fintype.card Vset hVft < Fintype.card (Fin (B + 1)) := by
        rw [Fintype.card_fin]; omega
      let f_enum : Fin (@Fintype.card Vset hVft) ≃ Vset := (@Fintype.equivFin Vset hVft).symm
      refine ⟨fun b ↦ if hb : b.val < @Fintype.card Vset hVft then
        (f_enum ⟨b.val, hb⟩).1 else [], ?_⟩
      intro x ⟨_, _, hxV⟩
      obtain ⟨idx, hidx⟩ := f_enum.surjective ⟨x, hxV⟩
      refine ⟨⟨idx.val, by omega⟩, ?_⟩
      simp only [idx.isLt, ↓reduceDIte]; exact congrArg Subtype.val hidx
    · exact ⟨fun _ ↦ [], fun _ ⟨_, hl, _⟩ ↦ absurd hl hlive⟩
  let gChoice : Q → Fin (n + 1) → Fin (B + 1) → List (Fin p) :=
    fun q len ↦ (hfiber q len).choose
  let decode : Param → List (Fin p) := fun ⟨qs, us, lens, bs⟩ ↦
    (us 0).1.map (· jx) ++
      (List.ofFn fun i : Fin N ↦ gChoice (qs i) (lens i) (bs i) ++ (us i.succ).1.map (· jx)).flatten
  have hsub : Target ⊆ Set.range decode := by
    rintro x ⟨hxlen, w, hw_acc, rfl⟩
    rw [List.length_map] at hxlen
    obtain ⟨states, uSegs, vSegs, hw_decomp, hu_lens, hv_loops⟩ :=
      exists_padded_path_loop_decomp A hw_acc
    have hv_le_n : ∀ i : Fin N, (vSegs i).length ≤ n := fun i ↦ by
      have htot := congrArg List.length hw_decomp
      rw [hxlen, List.length_append, List.length_flatten, List.map_ofFn] at htot
      simp only [Function.comp_def, List.length_append, List.sum_ofFn] at htot
      have hv_le_sum : (vSegs i).length ≤
          (uSegs 0).length + ∑ j : Fin N, ((vSegs j).length + (uSegs j.succ).length) :=
        le_add_of_nonneg_of_le (Nat.zero_le _)
          (le_trans (Nat.le_add_right (vSegs i).length (uSegs i.succ).length)
            (Finset.single_le_sum
              (f := fun j : Fin N ↦ (vSegs j).length + (uSegs j.succ).length)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))
      exact htot ▸ hv_le_sum
    let us : Fin (N + 1) → ShortWord := fun i ↦ ⟨uSegs i, hu_lens i⟩
    let lens : Fin N → Fin (n + 1) := fun i ↦ ⟨(vSegs i).length, Nat.lt_succ_of_le (hv_le_n i)⟩
    have hbs_ex : ∀ i : Fin N,
        ∃ b : Fin (B + 1), gChoice (states i) (lens i) b = (vSegs i).map (· jx) :=
      fun i ↦ (hfiber (states i) (lens i)).choose_spec _
        ⟨by simp [lens], (hv_loops i).1, vSegs i, by simp [lens], (hv_loops i).2, rfl⟩
    refine ⟨(states, us, lens, fun i ↦ (hbs_ex i).choose), ?_⟩
    dsimp only [decode, us]
    have hmap_decomp : w.map (· jx) = (uSegs 0).map (· jx) ++
        (List.ofFn fun i : Fin N ↦ (vSegs i).map (· jx) ++ (uSegs i.succ).map (· jx)).flatten := by
      conv_lhs => rw [hw_decomp]
      rw [List.map_append, List.map_flatten]
      congr 2; apply List.ext_getElem (by simp [N]); intro i hi1 hi2; simp [List.map_append]
    rw [hmap_decomp]; congr 2; apply List.ext_getElem <;> simp [(hbs_ex _).choose_spec]
  have hcard_param : Fintype.card Param = C_base * (B + 1) ^ N * (n + 1) ^ N := by
    dsimp only [Param, C_base, N, Q]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
  calc langSliceCount (S.projVarLang p jx) n = Target.ncard := rfl
    _ ≤ (Set.range decode).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ Fintype.card Param := by
        rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ Param]
        exact Set.ncard_image_le Set.finite_univ
    _ = C_base * (B + 1) ^ N * (n + 1) ^ N := hcard_param

/-- **Lemma 5** (`lem:eqv-growth`, lines 736–745 of `main.tex`): for any system
`S : SystemEqVal m d ℓ` (`2 ≤ p`) and variable `jx : Fin d`, the projection language
`L = S.projVarLang p jx` either has `langSliceCount L n ≥ c * p ^ n` for some `c > 0` and
infinitely many `n`, or `langSliceCount L n ≤ C * (n + 1) ^ c` for all `n`. -/
theorem valDFA_proj_growth_dichotomy {p : ℕ} (hp : 2 ≤ p) {m d ℓ : ℕ}
    (S : SystemEqVal m d ℓ) (jx : Fin d) :
    (∃ c : ℚ, 0 < c ∧ ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
      c * (p : ℚ) ^ n ≤ (langSliceCount (S.projVarLang p jx) n : ℚ)) ∨
    (∃ (c C : ℕ), ∀ n : ℕ, langSliceCount (S.projVarLang p jx) n ≤ C * (n + 1) ^ c) := by
  classical
  let Q := BoundedLinearState S.sys × (Fin ℓ → Fin 2)
  have _ : Fintype (BoundedLinearState S.sys) := fintypeBoundedLinearState S.sys
  by_cases hlive_deg1 : ∃ (q : Q) (f : ℕ → ℚ) (T : ℕ) (hT : 0 < T) (N₀ : ℕ) (P : Fin T → ℚ[X]),
      (S.toDFA p).IsLive q ∧
      (∀ n : ℕ, (cycleProjCount (S.toDFA p) q jx n : ℚ) = f (p ^ n)) ∧
      (∀ y : ℕ, N₀ ≤ y → f y = (P ⟨y % T, Nat.mod_lt y hT⟩).eval (y : ℚ)) ∧
      ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ N₀ ≤ p ^ n ∧ (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree = 1
  · left
    obtain ⟨q, f, T, hT, N₀, P, hlive, heq, hP, hinf⟩ := hlive_deg1
    have hex_res : ∃ r : Fin T, (P r).natDegree = 1 ∧
        ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ N₀ ≤ p ^ n ∧ ⟨p ^ n % T, Nat.mod_lt _ hT⟩ = r := by
      by_contra hnot_res; push Not at hnot_res
      choose M_res hM_res using hnot_res
      let M_fun : Fin T → ℕ := fun r ↦ if h : (P r).natDegree = 1 then M_res r h else 0
      obtain ⟨n, hn_ge, hn_N0, hdeg1⟩ := hinf (Finset.univ.sup M_fun)
      let r : Fin T := ⟨p ^ n % T, Nat.mod_lt _ hT⟩
      have hle_sup : M_res r hdeg1 ≤ Finset.univ.sup M_fun := by
        have h1 : M_fun r ≤ Finset.univ.sup M_fun := Finset.le_sup (Finset.mem_univ r)
        dsimp only [M_fun] at h1; split_ifs at h1 with h
        · exact h1
        · exact absurd hdeg1 h
      exact hM_res r hdeg1 n (hle_sup.trans hn_ge) hn_N0 rfl
    obtain ⟨r, hdeg_r, hinf_r⟩ := hex_res
    let a : ℚ := (P r).coeff 1; let b : ℚ := (P r).coeff 0
    have ha_ne : a ≠ 0 := by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr fun h0 : P r = 0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hdeg_r; exact Nat.zero_ne_add_one 0 hdeg_r
      rwa [Polynomial.leadingCoeff, hdeg_r] at hlc
    have hPr_eval : ∀ x : ℚ, (P r).eval x = a * x + b := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range, hdeg_r, Finset.sum_range_succ, Finset.sum_range_one]
      simp [a, b, mul_comm, add_comm]
    have ha_pos : 0 < a := by
      rcases lt_trichotomy a 0 with hlt | heq0 | hgt
      · exfalso
        let K : ℕ := ((|b| + 1) / (-a)).num.natAbs + 2
        obtain ⟨n, hn_K, hn_N0, hr_eq⟩ := hinf_r K
        have hnonneg : 0 ≤ f (p ^ n) := by rw [← heq n]; exact Nat.cast_nonneg _
        rw [hP (p ^ n) hn_N0, hr_eq, hPr_eval] at hnonneg
        have hxn : (K : ℚ) ≤ (p ^ n : ℕ) :=
          Nat.cast_le.mpr (hn_K.trans (Nat.lt_pow_self (by omega : 1 < p)).le)
        have hneg_a : 0 < -a := neg_pos.mpr hlt
        set R : ℚ := (|b| + 1) / (-a)
        have hK_ge : (|b| + 1) / (-a) ≤ (K : ℚ) :=
          (rat_le_natAbs_num R).trans (Nat.cast_le.mpr (by dsimp only [K, R]; omega))
        have hmul := mul_le_mul_of_nonneg_left (hK_ge.trans hxn) hneg_a.le
        rw [mul_div_cancel₀ _ hneg_a.ne'] at hmul
        have hb_le : b ≤ |b| := le_abs_self b; linarith
      · exact absurd heq0 ha_ne
      · exact hgt
    obtain ⟨⟨u₀, hu₀⟩, ⟨w₀, qf, hqf, hw₀⟩⟩ := hlive
    let shift : ℕ := u₀.length + w₀.length
    refine ⟨(a / 2) / (p : ℚ) ^ shift, by positivity, fun M ↦ ?_⟩
    let M₁ : ℕ := M + ((2 * (|b| + 1) / a).num.natAbs + 2)
    obtain ⟨m, hm_ge, hm_N0, hr_eq⟩ := hinf_r M₁
    refine ⟨m + shift, by omega, ?_⟩
    have hm_large : (2 * (|b| + 1) / a) ≤ (p ^ m : ℕ) := by
      set R : ℚ := 2 * (|b| + 1) / a
      have hM1_ge : R ≤ (M₁ : ℚ) :=
        (rat_le_natAbs_num R).trans (Nat.cast_le.mpr (by dsimp only [M₁, R]; omega))
      exact hM1_ge.trans (Nat.cast_le.mpr (hm_ge.trans (Nat.lt_pow_self (by omega : 1 < p)).le))
    have hcyc_ge : (a / 2) * (p : ℚ) ^ m ≤ (cycleProjCount (S.toDFA p) q jx m : ℚ) := by
      rw [heq m, hP (p ^ m) hm_N0, hr_eq, hPr_eval]
      have hmul := mul_le_mul_of_nonneg_left hm_large ha_pos.le
      rw [mul_div_cancel₀ _ ha_pos.ne'] at hmul
      have hb_abs : -|b| ≤ b := neg_abs_le b; push_cast at hmul ⊢; linarith
    let C_set : Set (List (Fin p)) :=
      {x : List (Fin p) | ∃ v : List (Fin d → Fin p),
        v.length = m ∧ (S.toDFA p).Reaches q v q ∧ v.map (· jx) = x}
    let L_set : Set (List (Fin p)) :=
      {x : List (Fin p) | x.length = m + shift ∧ x ∈ S.projVarLang p jx}
    let emb : List (Fin p) → List (Fin p) := fun x ↦ u₀.map (· jx) ++ x ++ w₀.map (· jx)
    have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦ by
      dsimp only [emb] at h; exact List.append_cancel_left (List.append_cancel_right h)
    have hemb_img : emb '' C_set ⊆ L_set := by
      rintro _ ⟨x, ⟨v, hvlen, hvloop, rfl⟩, rfl⟩
      refine ⟨?_, u₀ ++ v ++ w₀, ⟨qf, hqf, ?_⟩, ?_⟩
      · simp only [emb, shift, List.length_append, List.length_map, hvlen]; omega
      · exact ((S.toDFA p).reaches_append _ _ _ _).mpr
          ⟨q, ((S.toDFA p).reaches_append _ _ _ _).mpr ⟨q, hu₀, hvloop⟩, hw₀⟩
      · dsimp only [emb]; simp [List.map_append]
    have hfin_L : L_set.Finite :=
      (finite_setOf_length_eq hp (m + shift) (· ∈ S.projVarLang p jx)).subset
        fun _ h ↦ ⟨h.2, h.1⟩
    have hcount_le : cycleProjCount (S.toDFA p) q jx m ≤
        langSliceCount (S.projVarLang p jx) (m + shift) := by
      calc cycleProjCount (S.toDFA p) q jx m = C_set.ncard := rfl
        _ = (emb '' C_set).ncard := (hemb_inj.injOn).ncard_image.symm
        _ ≤ L_set.ncard := Set.ncard_le_ncard hemb_img hfin_L
        _ = langSliceCount (S.projVarLang p jx) (m + shift) := rfl
    have hcount_le_Q : (cycleProjCount (S.toDFA p) q jx m : ℚ) ≤
        (langSliceCount (S.projVarLang p jx) (m + shift) : ℚ) := Nat.cast_le.mpr hcount_le
    have hpow_shift : (a / 2) / (p : ℚ) ^ shift * (p : ℚ) ^ (m + shift) =
        (a / 2) * (p : ℚ) ^ m := by
      have hne_s : (p : ℚ) ^ shift ≠ 0 := pow_ne_zero _ (by positivity)
      rw [pow_add (p : ℚ) m shift, div_mul_eq_mul_div, ← mul_assoc,
        mul_div_cancel_right₀ _ hne_s]
    linarith [hcyc_ge, hcount_le_Q, hpow_shift]
  · right
    push Not at hlive_deg1
    have hq_bd : ∀ q : Q, (S.toDFA p).IsLive q →
        ∃ Bq : ℕ, ∀ n : ℕ, cycleProjCount (S.toDFA p) q jx n ≤ Bq := by
      intro q hlive
      obtain ⟨f, _, heq, T, hT, N₀, P, hP, hdeg⟩ :=
        cycleProjCount_val_eventuallyQuasiPoly hp S q jx
      obtain ⟨M₀, hM₀⟩ := hlive_deg1 q f T hT N₀ P hlive heq hP
      set L₀ : ℕ := max M₀ N₀
      set C_const : ℕ := Finset.univ.sup fun r : Fin T ↦ ((P r).coeff 0).num.natAbs
      refine ⟨(∑ n ∈ range L₀, cycleProjCount (S.toDFA p) q jx n) + C_const, fun n ↦ ?_⟩
      by_cases hn : n < L₀
      · exact Nat.le_add_right_of_le
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hn))
      · rw [not_lt] at hn
        have hp_ge : N₀ ≤ p ^ n :=
          (le_max_right M₀ N₀).trans (hn.trans (Nat.lt_pow_self (by omega : 1 < p)).le)
        have hdeg_ne1 := hM₀ n ((le_max_left M₀ N₀).trans hn) hp_ge
        have hdeg_le1 := hdeg n hp_ge
        have hdeg0 : (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree = 0 := by omega
        obtain ⟨c₀, hc₀⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
        have hc₀_val : c₀ = (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).coeff 0 := by rw [← hc₀]; simp
        have hfe : (cycleProjCount (S.toDFA p) q jx n : ℚ) = c₀ := by
          rw [heq n, hP (p ^ n) hp_ge, ← hc₀, Polynomial.eval_C]
        have hc₀_nat : cycleProjCount (S.toDFA p) q jx n ≤ c₀.num.natAbs := by
          have hden1 : c₀.den = 1 := by have := congrArg Rat.den hfe; simpa using this.symm
          have hnum_eq : (cycleProjCount (S.toDFA p) q jx n : ℤ) = c₀.num := by
            have := congrArg Rat.num hfe; simpa using this
          omega
        have hc₀_le : c₀.num.natAbs ≤ C_const := by
          rw [hc₀_val]
          exact Finset.le_sup (f := fun r : Fin T ↦ ((P r).coeff 0).num.natAbs)
            (Finset.mem_univ _)
        exact Nat.le_add_left_of_le (hc₀_nat.trans hc₀_le)
    choose B_of hB_of using hq_bd
    let B_all : ℕ := Finset.univ.sup fun q : Q ↦ if h : (S.toDFA p).IsLive q then B_of q h else 0
    refine langSliceCount_proj_le_of_live_bound hp S jx (B := B_all) fun q hlive n ↦ ?_
    calc cycleProjCount (S.toDFA p) q jx n ≤ B_of q hlive := hB_of q hlive n
      _ ≤ B_all := by
        have hle := Finset.le_sup
          (f := fun q : Q ↦ if h : (S.toDFA p).IsLive q then B_of q h else 0)
          (Finset.mem_univ q)
        simpa [hlive] using hle

/-! ### 2. Density Dichotomy (Corollary 1 `cor:eba-density`) and Non-Definability -/

private lemma bitLengthCount_evalLangMSD_projZeroLang_le {p : ℕ} (hp : 2 ≤ p) {m d ℓ : ℕ}
    (S : SystemEqVal m (1 + d) ℓ) :
    ∃ K : ℕ, ∀ {n : ℕ}, 1 ≤ n → bitLengthCount p (evalLangMSD p (S.projZeroLang p)) n ≤
      langSliceCount (S.projZeroLang p) (n + K) := by
  classical
  let A := S.toDFA p
  let Q := BoundedLinearState S.sys × (Fin ℓ → Fin 2)
  have _ : Fintype (BoundedLinearState S.sys) := fintypeBoundedLinearState S.sys
  let K := Fintype.card Q
  refine ⟨K, fun {n} hn ↦ ?_⟩
  have hp0 : 0 < p := by omega
  have hpump : ∀ (L : ℕ) (w : List (Fin (1 + d) → Fin p)),
      w.length = L → w ∈ A.accepts → evalWordMSD p (w.map (· 0)) < p ^ n →
      ∃ w' ∈ A.accepts, w'.length ≤ n + K ∧
        evalWordMSD p (w'.map (· 0)) = evalWordMSD p (w.map (· 0)) := by
    intro L; induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro w hlen hw_acc hlt
      by_cases hshort : w.length ≤ n + K
      · exact ⟨w, hw_acc, hshort, rfl⟩
      · rw [not_le] at hshort
        let prefLen : ℕ := w.length - n
        have hpref_gt : K < prefLen := by dsimp only [prefLen]; omega
        have hpref_zero : ∀ (i : ℕ) (hi : i < prefLen),
            ((w[i]'(by dsimp only [prefLen] at hi; omega)) 0).val = 0 := by
          intro i hi
          have hi_w : i < w.length := by dsimp only [prefLen] at hi; omega
          have hsplit : w = w.take i ++ ((w[i]'hi_w) :: w.drop (i + 1)) := by
            conv_lhs => rw [← List.take_append_drop i w]
            rw [List.drop_eq_getElem_cons hi_w]
          have heval := congrArg (evalWordMSD p ∘ List.map (· 0)) hsplit
          dsimp only [Function.comp_def] at heval
          rw [List.map_append, List.map_cons, evalWordMSD_append, evalWordMSD_cons,
            List.length_map] at heval
          rw [heval] at hlt
          have hdrop_len : (w.drop (i + 1)).length ≥ n := by
            rw [List.length_drop]; dsimp only [prefLen] at hi; omega
          by_contra hne
          have ha_pos : 1 ≤ ((w[i]'hi_w) 0).val := Nat.pos_of_ne_zero hne
          have hpow1 : p ^ n ≤ p ^ (w.drop (i + 1)).length := Nat.pow_le_pow_right hp0 hdrop_len
          have hmul : 1 * p ^ (w.drop (i + 1)).length ≤
              ((w[i]'hi_w) 0).val * p ^ (w.drop (i + 1)).length :=
            Nat.mul_le_mul_right _ ha_pos
          omega
        obtain ⟨qf, hqf, hreach0⟩ := hw_acc
        have hstep_pos : ∀ idx : Fin (K + 1),
            ∃ s : Q, A.Reaches A.start (w.take idx.val) s ∧ A.Reaches s (w.drop idx.val) qf :=
          fun idx ↦ reaches_take_of_reaches A hreach0 idx.val (by omega)
        let fState : Fin (K + 1) → Q := fun idx ↦ (hstep_pos idx).choose
        have hcard_lt : Fintype.card Q < Fintype.card (Fin (K + 1)) := by simp [K]
        obtain ⟨i₁, i₂, hne, heq_s⟩ := Fintype.exists_ne_map_eq_of_card_lt fState hcard_lt
        let a : ℕ := min i₁.val i₂.val; let b : ℕ := max i₁.val i₂.val
        have hab_lt : a < b := by
          have : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hne; dsimp only [a, b]; omega
        have hb_le_K : b ≤ K := by dsimp only [b]; omega
        have hstate_eq : fState ⟨a, by omega⟩ = fState ⟨b, by omega⟩ := by
          dsimp only [a, b]; rcases le_total i₁.val i₂.val with hle | hle
          · simp [Nat.min_eq_left hle, Nat.max_eq_right hle, heq_s]
          · simp [Nat.min_eq_right hle, Nat.max_eq_left hle, heq_s.symm]
        let w' : List (Fin (1 + d) → Fin p) := w.take a ++ w.drop b
        have hw'_len_lt : w'.length < L := by
          dsimp only [w']; rw [List.length_append, List.length_take, List.length_drop]; omega
        have hw'_acc : w' ∈ A.accepts := by
          refine ⟨qf, hqf, (A.reaches_append _ _ _ _).mpr ?_⟩
          refine ⟨fState ⟨a, by omega⟩, (hstep_pos ⟨a, by omega⟩).choose_spec.1, ?_⟩
          rw [hstate_eq]; exact (hstep_pos ⟨b, by omega⟩).choose_spec.2
        have heval_w' : evalWordMSD p (w'.map (· 0)) = evalWordMSD p (w.map (· 0)) := by
          have htake_a_zero : ∀ d ∈ (w.take a).map (· 0), d.val = 0 := by
            intro d hd; rw [List.mem_map] at hd; obtain ⟨u, hu, rfl⟩ := hd
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
            rw [List.length_take] at hidx; rw [List.getElem_take]; exact hpref_zero idx (by omega)
          have htake_b_zero : ∀ d ∈ (w.take b).map (· 0), d.val = 0 := by
            intro d hd; rw [List.mem_map] at hd; obtain ⟨u, hu, rfl⟩ := hd
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
            rw [List.length_take] at hidx; rw [List.getElem_take]; exact hpref_zero idx (by omega)
          have hzero_eval : ∀ (l : List (Fin p)), (∀ d ∈ l, d.val = 0) → evalWordMSD p l = 0 := by
            intro l hl; induction l with
            | nil => rfl
            | cons c t ihl =>
              rw [evalWordMSD_cons, hl c List.mem_cons_self,
                ihl fun x hx ↦ hl x (List.mem_cons_of_mem c hx)]
              simp
          have hw_orig : w = w.take b ++ w.drop b := (List.take_append_drop b w).symm
          dsimp only [w']
          rw [List.map_append, evalWordMSD_append, hzero_eval _ htake_a_zero,
            Nat.zero_mul, Nat.zero_add]
          conv_rhs => rw [hw_orig, List.map_append, evalWordMSD_append, hzero_eval _ htake_b_zero,
            Nat.zero_mul, Nat.zero_add]
        obtain ⟨w'', hw''_acc, hw''_len, hw''_eq⟩ :=
          ih w'.length hw'_len_lt w' rfl hw'_acc (heval_w'.symm ▸ hlt)
        exact ⟨w'', hw''_acc, hw''_len, hw''_eq.trans heval_w'⟩
  have hfin_words : {u : List (Fin p) | u.length = n + K ∧ u ∈ S.projZeroLang p}.Finite :=
    (finite_setOf_length_eq hp (n + K) (· ∈ S.projZeroLang p)).subset fun _ h ↦ ⟨h.2, h.1⟩
  have hsub : evalLangMSD p (S.projZeroLang p) ∩ Set.Ico (p ^ (n - 1)) (p ^ n) ⊆
      evalWordMSD p '' {u : List (Fin p) | u.length = n + K ∧ u ∈ S.projZeroLang p} := by
    rintro x ⟨⟨u, ⟨w, hw_acc, rfl⟩, rfl⟩, _, hxhi⟩
    obtain ⟨w', hw'_acc, hw'_len, heval_eq⟩ := hpump w.length w rfl hw_acc hxhi
    have hpad_u : ∀ (m : ℕ) (v : List (Fin p)), v ∈ S.projZeroLang p →
        List.replicate m ⟨0, hp0⟩ ++ v ∈ S.projZeroLang p := by
      intro m v hv; induction m with
      | zero => exact hv
      | succ m ihm =>
        rw [List.replicate_succ, List.cons_append]; exact S.projZeroLang_cons_zero hp _ ihm
    let padLen : ℕ := (n + K) - w'.length
    refine ⟨List.replicate padLen ⟨0, hp0⟩ ++ w'.map (· 0),
      ⟨?_, hpad_u padLen _ ⟨w', hw'_acc, rfl⟩⟩, ?_⟩
    · rw [List.length_append, List.length_replicate, List.length_map]; omega
    · have : NeZero p := ⟨by omega⟩; have hz0 : (⟨0, hp0⟩ : Fin p) = 0 := rfl
      rw [hz0, evalWordMSD_replicate_zero_append, heval_eq]
  exact (Set.ncard_le_ncard hsub (hfin_words.image _)).trans (Set.ncard_image_le hfin_words)

private lemma exists_bitLengthCount_ge_of_langSliceCount_ge {p : ℕ} (hp : 2 ≤ p)
    (L : Language (Fin p)) {c : ℚ} (hc : 0 < c)
    (hinf : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ c * (p : ℚ) ^ N ≤ (langSliceCount L N : ℚ)) :
    ∃ c' : ℚ, 0 < c' ∧ ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
      c' * (p : ℚ) ^ n ≤ (bitLengthCount p (evalLangMSD p L) n : ℚ) := by
  have hp0 : 0 < p := by omega
  let R : ℕ := ((2 / c).num.natAbs) + 2
  have hR_pos : 0 < R := by dsimp only [R]; omega
  have hR_pow : 2 ≤ c * (p : ℚ) ^ R := by
    set Q0 : ℚ := 2 / c
    have hR_ge : 2 / c ≤ (p : ℚ) ^ R := by
      have h1 : (R : ℚ) ≤ (p ^ R : ℕ) := Nat.cast_le.mpr (Nat.lt_pow_self (by omega : 1 < p)).le
      have h2 : 2 / c ≤ (R : ℚ) :=
        (rat_le_natAbs_num Q0).trans (Nat.cast_le.mpr (by dsimp only [R, Q0]; omega))
      push_cast at h1; exact h2.trans h1
    have hmul := mul_le_mul_of_nonneg_left hR_ge hc.le; rwa [mul_div_cancel₀ _ hc.ne'] at hmul
  refine ⟨c / (2 * (R : ℚ)), by positivity, fun M ↦ ?_⟩
  obtain ⟨N, hN_ge, hN_cnt⟩ := hinf (M + R + 1)
  let W : Set (List (Fin p)) := {u : List (Fin p) | u.length = N ∧ u ∈ L}
  have hW_fin : W.Finite := (finite_setOf_length_eq hp N (· ∈ L)).subset fun _ h ↦ ⟨h.2, h.1⟩
  have hinj_W : W.InjOn (evalWordMSD p) := fun u₁ hu₁ u₂ hu₂ h ↦
    evalWordMSD_injective_of_length_eq hp (hu₁.1.trans hu₂.1.symm) h
  let Img : Set ℕ := evalWordMSD p '' W
  have hImg_sub : Img ⊆ evalLangMSD p L ∩ Set.Iio (p ^ N) := by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨⟨u, hu.2, rfl⟩, hu.1 ▸ evalWordMSD_lt_pow hp u⟩
  let Low : Set ℕ := Set.Iio (p ^ (N - R))
  have hLow_card : Low.ncard = p ^ (N - R) := by
    have : Low = (Finset.range (p ^ (N - R)) : Set ℕ) := by ext x; simp [Low]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  let High : Set ℕ := evalLangMSD p L ∩ Set.Ico (p ^ (N - R)) (p ^ N)
  have hHigh_fin : High.Finite := (Set.finite_lt_nat (p ^ N)).subset (fun _ h ↦ h.2.2)
  have hImg_split : Img ⊆ High ∪ Low := by
    rintro x hx; obtain ⟨hxL, hxlt⟩ := hImg_sub hx
    by_cases hlow : x < p ^ (N - R)
    · exact Or.inr hlow
    · exact Or.inl ⟨hxL, Nat.not_lt.mp hlow, hxlt⟩
  have hHigh_ge_nat : W.ncard ≤ High.ncard + p ^ (N - R) := by
    calc W.ncard = Img.ncard := hinj_W.ncard_image.symm
      _ ≤ (High ∪ Low).ncard :=
          Set.ncard_le_ncard hImg_split (hHigh_fin.union (Set.finite_lt_nat _))
      _ ≤ High.ncard + Low.ncard := Set.ncard_union_le High Low
      _ = High.ncard + p ^ (N - R) := by rw [hLow_card]
  have hHigh_ge_Q : (c / 2) * (p : ℚ) ^ N ≤ (High.ncard : ℚ) := by
    have h1 : (langSliceCount L N : ℚ) ≤ (High.ncard : ℚ) + ((p ^ (N - R) : ℕ) : ℚ) := by
      exact_mod_cast hHigh_ge_nat
    have hpow_eq : ((p ^ (N - R) : ℕ) : ℚ) * (p : ℚ) ^ R = (p : ℚ) ^ N := by
      push_cast; rw [← pow_add]; congr 1; omega
    have h2 : ((p ^ (N - R) : ℕ) : ℚ) ≤ (c / 2) * (p : ℚ) ^ N := by
      have hm := mul_le_mul_of_nonneg_left hR_pow (Nat.cast_nonneg (p ^ (N - R)))
      rw [← mul_assoc, mul_comm ((p ^ (N - R) : ℕ) : ℚ) c, mul_assoc, hpow_eq] at hm
      linarith
    linarith [hN_cnt, h1, h2]
  have hHigh_union : High ⊆ ⋃ r : Fin R,
      (evalLangMSD p L ∩ Set.Ico (p ^ ((N - R + r.val + 1) - 1)) (p ^ (N - R + r.val + 1))) := by
    rintro x ⟨hxL, hxlo, hxhi⟩; rw [Set.mem_iUnion]
    have hex_k : ∃ r : ℕ, r < R ∧ x < p ^ (N - R + r + 1) := by
      refine ⟨R - 1, Nat.sub_lt hR_pos zero_lt_one, ?_⟩; convert hxhi using 2; omega
    let rMin := Nat.find hex_k; have hrMin_spec := Nat.find_spec hex_k
    refine ⟨⟨rMin, hrMin_spec.1⟩, hxL, ?_, hrMin_spec.2⟩
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos rMin with hr0 | hrpos
    · simpa [hr0] using hxlo
    · have hnot := Nat.find_min hex_k (Nat.sub_lt hrpos zero_lt_one)
      push Not at hnot; have hge := hnot (by omega); convert hge using 2; omega
  have hsum_ge : (High.ncard : ℚ) ≤ ∑ r : Fin R,
      (bitLengthCount p (evalLangMSD p L) (N - R + r.val + 1) : ℚ) := by
    have hnat : High.ncard ≤ ∑ r : Fin R,
        bitLengthCount p (evalLangMSD p L) (N - R + r.val + 1) := by
      calc High.ncard ≤ (⋃ r : Fin R,
            (evalLangMSD p L ∩
              Set.Ico (p ^ ((N - R + r.val + 1) - 1)) (p ^ (N - R + r.val + 1)))).ncard :=
            Set.ncard_le_ncard hHigh_union
              (Set.finite_iUnion fun _ ↦ (Set.finite_lt_nat _).subset fun _ h ↦ h.2.2)
        _ ≤ ∑ r : Fin R, bitLengthCount p (evalLangMSD p L) (N - R + r.val + 1) :=
            ncard_iUnion_fin_le R _
    exact_mod_cast hnat
  have hex_r : ∃ r : Fin R,
      (c / (2 * (R : ℚ))) * (p : ℚ) ^ N ≤
        (bitLengthCount p (evalLangMSD p L) (N - R + r.val + 1) : ℚ) := by
    by_contra hnot; push Not at hnot
    have hsum_lt : ∑ r : Fin R, (bitLengthCount p (evalLangMSD p L) (N - R + r.val + 1) : ℚ) <
        ∑ _r : Fin R, (c / (2 * (R : ℚ))) * (p : ℚ) ^ N :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hR_pos⟩⟩) fun r _ ↦ hnot r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hprod : (R : ℚ) * ((c / (2 * (R : ℚ))) * (p : ℚ) ^ N) = (c / 2) * (p : ℚ) ^ N := by
      have hR_ne : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      calc (R : ℚ) * ((c / (2 * (R : ℚ))) * (p : ℚ) ^ N)
          = (((R : ℚ) * c) / ((R : ℚ) * 2)) * (p : ℚ) ^ N := by ring
        _ = (c / 2) * (p : ℚ) ^ N := by rw [mul_div_mul_left c 2 hR_ne]
    linarith [hHigh_ge_Q, hsum_ge, hsum_lt, hprod]
  obtain ⟨r, hr_ge⟩ := hex_r
  refine ⟨N - R + r.val + 1, by omega, ?_⟩
  have hpow_le : (p : ℚ) ^ (N - R + r.val + 1) ≤ (p : ℚ) ^ N :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
  have hmul_le : (c / (2 * (R : ℚ))) * (p : ℚ) ^ (N - R + r.val + 1) ≤
      (c / (2 * (R : ℚ))) * (p : ℚ) ^ N := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact hmul_le.trans hr_ge

/-- **Corollary 1** (`cor:eba-density`, lines 793–802 of `main.tex`): for any unary
$\Sigma_1$-formula `φ : BuchiRelFormula 1` in base `p ≥ 2` defining
$M = \{x \in \mathbb{N} \mid \varphi(x)\}$, either:
(i) $d_M(n) \ge c \cdot p^n$ for some constant $c > 0$ and infinitely many $n \in \mathbb{N}$; or
(ii) $d_M(n) \le C \cdot (n + 1)^c$ for some constants $c, C \in \mathbb{N}$ and all $n$. -/
theorem sigmaOneBA_density_dichotomy {p : ℕ} (hp : 2 ≤ p)
    (φ : BuchiRelFormula 1) (hsig : φ.IsSigma 1) :
    let M : Set ℕ := {x : ℕ | φ.Realize p ![x]}
    (∃ c : ℚ, 0 < c ∧ ∀ M₀ : ℕ, ∃ n : ℕ, M₀ ≤ n ∧
      c * (p : ℚ) ^ n ≤ (bitLengthCount p M n : ℚ)) ∨
    (∃ (c C : ℕ), ∀ n : ℕ, bitLengthCount p M n ≤ C * (n + 1) ^ c) := by
  intro M
  obtain ⟨N, D, hM_eq⟩ := exists_fin_systemEqVal_of_isSigmaOne hp φ hsig
  by_cases hex_exp : ∃ i : Fin N, ∃ c : ℚ, 0 < c ∧ ∀ M₀ : ℕ, ∃ n : ℕ, M₀ ≤ n ∧
      c * (p : ℚ) ^ n ≤ (langSliceCount ((D i).sys.projZeroLang p) n : ℚ)
  · left
    obtain ⟨i, c, hc, hinf⟩ := hex_exp
    obtain ⟨c', hc', hinf'⟩ :=
      exists_bitLengthCount_ge_of_langSliceCount_ge hp ((D i).sys.projZeroLang p) hc hinf
    refine ⟨c', hc', fun M₀ ↦ ?_⟩
    obtain ⟨n, hn_ge, hn_bd⟩ := hinf' M₀
    refine ⟨n, hn_ge, hn_bd.trans (Nat.cast_le.mpr ?_)⟩
    have hsub : evalLangMSD p ((D i).sys.projZeroLang p) ∩ Set.Ico (p ^ (n - 1)) (p ^ n) ⊆
        M ∩ Set.Ico (p ^ (n - 1)) (p ^ n) := by
      rintro x ⟨hx_i, hx_ico⟩; refine ⟨?_, hx_ico⟩
      dsimp only [M]; rw [hM_eq]; exact Set.mem_iUnion.mpr ⟨i, hx_i⟩
    exact Set.ncard_le_ncard hsub ((Set.finite_lt_nat (p ^ n)).subset fun _ h ↦ h.2.2)
  · right
    have hpoly_i : ∀ i : Fin N, ∃ (ci Ci : ℕ), ∀ n : ℕ,
        bitLengthCount p (evalLangMSD p ((D i).sys.projZeroLang p)) n ≤ Ci * (n + 1) ^ ci := by
      intro i
      rcases valDFA_proj_growth_dichotomy hp (D i).sys 0 with h1 | ⟨ci, Ci, hci⟩
      · exact absurd ⟨i, h1⟩ hex_exp
      · obtain ⟨K, hK⟩ := bitLengthCount_evalLangMSD_projZeroLang_le hp (D i).sys
        refine ⟨ci, Ci * (K + 1) ^ ci + 1, fun n ↦ ?_⟩
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · have h0 : bitLengthCount p (evalLangMSD p ((D i).sys.projZeroLang p)) 0 ≤ 1 := by
            have hsub : evalLangMSD p ((D i).sys.projZeroLang p) ∩ Set.Ico (p ^ 0) (p ^ 0) = ∅ := by
              ext x; simp
            rw [bitLengthCount_def, hsub, Set.ncard_empty]; exact Nat.zero_le 1
          calc bitLengthCount p (evalLangMSD p ((D i).sys.projZeroLang p)) 0 ≤ 1 := h0
            _ ≤ (Ci * (K + 1) ^ ci + 1) * (0 + 1) ^ ci := by simp
        · calc bitLengthCount p (evalLangMSD p ((D i).sys.projZeroLang p)) n
              ≤ langSliceCount ((D i).sys.projZeroLang p) (n + K) := hK hnpos
            _ ≤ Ci * (n + K + 1) ^ ci := hci (n + K)
            _ ≤ Ci * ((K + 1) * (n + 1)) ^ ci :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
            _ = (Ci * (K + 1) ^ ci) * (n + 1) ^ ci := by rw [Nat.mul_pow]; ring
            _ ≤ (Ci * (K + 1) ^ ci + 1) * (n + 1) ^ ci :=
                Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    choose c_of C_of h_of using hpoly_i
    let cMax : ℕ := Finset.univ.sup c_of; let CSum : ℕ := ∑ i : Fin N, C_of i
    refine ⟨cMax, CSum, fun n ↦ ?_⟩
    have hM_sub : M ∩ Set.Ico (p ^ (n - 1)) (p ^ n) ⊆
        ⋃ i : Fin N,
          (evalLangMSD p ((D i).sys.projZeroLang p) ∩ Set.Ico (p ^ (n - 1)) (p ^ n)) := by
      rintro x ⟨hxM, hx_ico⟩
      dsimp only [M] at hxM; rw [hM_eq, Set.mem_iUnion] at hxM
      obtain ⟨i, hxi⟩ := hxM; exact Set.mem_iUnion.mpr ⟨i, hxi, hx_ico⟩
    calc bitLengthCount p M n
        ≤ (⋃ i : Fin N, (evalLangMSD p ((D i).sys.projZeroLang p) ∩
            Set.Ico (p ^ (n - 1)) (p ^ n))).ncard :=
          Set.ncard_le_ncard hM_sub
            (Set.finite_iUnion fun _ ↦ (Set.finite_lt_nat (p ^ n)).subset fun _ h ↦ h.2.2)
      _ ≤ ∑ i : Fin N, bitLengthCount p (evalLangMSD p ((D i).sys.projZeroLang p)) n :=
          ncard_iUnion_fin_le N _
      _ ≤ ∑ i : Fin N, C_of i * (n + 1) ^ c_of i := Finset.sum_le_sum fun i _ ↦ h_of i n
      _ ≤ ∑ i : Fin N, C_of i * (n + 1) ^ cMax :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i)))
      _ = CSum * (n + 1) ^ cMax := by rw [← Finset.sum_mul]

/-- **Corollary 2** (`cor:eba-definability`, lines 818–822 of `main.tex`): if
$M \subseteq \mathbb{N}$ has super-polynomial and sub-exponential bit-length density
($d_M(n) \neq O(n^c)$ for all $c \ge 0$ and $d_M(n) = o(p^n)$), then
$M \notin \Sigma_1\text{-}\mathbf{BA}_p$. -/
theorem not_mem_sigmaOneBA_of_intermediate_growth {p : ℕ} (hp : 2 ≤ p) (M : Set ℕ)
    (hsuper : ∀ (c C : ℕ), ∃ n : ℕ, C * (n + 1) ^ c < bitLengthCount p M n)
    (hsub : ∀ c : ℚ, 0 < c → ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n →
      (bitLengthCount p M n : ℚ) < c * (p : ℚ) ^ n) :
    M ∉ definableSigmaBA p 1 := by
  rintro ⟨φ, hsig, hM_iff⟩
  have hM_eq : M = {x : ℕ | φ.Realize p ![x]} := Set.ext hM_iff
  rcases sigmaOneBA_density_dichotomy hp φ hsig with ⟨c, hc, hinf⟩ | ⟨c, C, hpoly⟩
  · obtain ⟨M₀, hM₀⟩ := hsub c hc; obtain ⟨n, hn_ge, hn_ge_c⟩ := hinf M₀
    have hn_lt := hM₀ n hn_ge; rw [← hM_eq] at hn_ge_c; linarith
  · obtain ⟨n, hn_gt⟩ := hsuper c C; have hn_le := hpoly n; rw [← hM_eq] at hn_le; omega

/-! ### 3. Witness $(10 \mid 01)^*$ and Strict Expressiveness Separation (Theorem 1 `thm:main`) -/

/-- Inductive characterization of words in $(10 \mid 01)^* \subseteq \Sigma_p^*$ (`2 ≤ p`). -/
inductive TwoPairsAltWord (p : ℕ) (hp : 2 ≤ p) : List (Fin p) → Prop
  | nil : TwoPairsAltWord p hp []
  | cons_one_zero {w : List (Fin p)} (hw : TwoPairsAltWord p hp w) :
      TwoPairsAltWord p hp (⟨1, by omega⟩ :: ⟨0, by omega⟩ :: w)
  | cons_zero_one {w : List (Fin p)} (hw : TwoPairsAltWord p hp w) :
      TwoPairsAltWord p hp (⟨0, by omega⟩ :: ⟨1, by omega⟩ :: w)

/-- The language $L = (10 \mid 01)^* \subseteq \Sigma_p^*$. -/
def twoPairsAltLang (p : ℕ) (hp : 2 ≤ p) : Language (Fin p) :=
  {w : List (Fin p) | TwoPairsAltWord p hp w}

private lemma twoPairsAltWord_length_even {p : ℕ} {hp : 2 ≤ p} {w : List (Fin p)}
    (hw : TwoPairsAltWord p hp w) : ∃ k : ℕ, w.length = 2 * k := by
  induction hw with
  | nil => exact ⟨0, rfl⟩
  | cons_one_zero _ ih =>
    obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, by simp only [List.length_cons, hk]; omega⟩
  | cons_zero_one _ ih =>
    obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, by simp only [List.length_cons, hk]; omega⟩

private lemma twoPairsAltWord_append {p : ℕ} {hp : 2 ≤ p} {u v : List (Fin p)}
    (hu : TwoPairsAltWord p hp u) (hv : TwoPairsAltWord p hp v) :
    TwoPairsAltWord p hp (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons_one_zero _ ih => exact .cons_one_zero ih
  | cons_zero_one _ ih => exact .cons_zero_one ih

private def twoPairsAltPartialDFA (p : ℕ) (_hp : 2 ≤ p) : PartialDFA (Fin 3) (Fin p) where
  step
    | 0, a => if a.val = 1 then some 1 else if a.val = 0 then some 2 else none
    | 1, a => if a.val = 0 then some 0 else none
    | 2, a => if a.val = 1 then some 0 else none
  start := 0
  accept := {0}

private lemma reaches_twoPairsAltPartialDFA_zero_iff (p : ℕ) (hp : 2 ≤ p) (w : List (Fin p)) :
    (twoPairsAltPartialDFA p hp).Reaches 0 w 0 ↔ TwoPairsAltWord p hp w := by
  have haux : ∀ (n : ℕ) (u : List (Fin p)), u.length = n →
      ((twoPairsAltPartialDFA p hp).Reaches 0 u 0 ↔ TwoPairsAltWord p hp u) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hlen
      rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [twoPairsAltPartialDFA, TwoPairsAltWord.nil]
      · simp only [PartialDFA.reaches_cons, PartialDFA.reaches_nil]
        dsimp only [twoPairsAltPartialDFA]
        constructor
        · rintro ⟨s, hs, rfl⟩; split_ifs at hs <;> cases hs
        · intro h; cases h
      · rw [PartialDFA.reaches_cons]
        have hlen_t : t.length < n := by simp only [List.length_cons] at hlen; omega
        constructor
        · rintro ⟨s, hs, s', hs', hr⟩
          dsimp only [twoPairsAltPartialDFA] at hs
          split_ifs at hs with ha1 ha0
          · cases hs; dsimp only [twoPairsAltPartialDFA] at hs'
            split_ifs at hs' with hb0
            · cases hs'
              have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1
              have hb_eq : b = ⟨0, by omega⟩ := Fin.ext hb0
              rw [ha_eq, hb_eq]
              exact .cons_one_zero ((ih t.length hlen_t t rfl).mp hr)
          · cases hs; dsimp only [twoPairsAltPartialDFA] at hs'
            split_ifs at hs' with hb1
            · cases hs'
              have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
              have hb_eq : b = ⟨1, by omega⟩ := Fin.ext hb1
              rw [ha_eq, hb_eq]
              exact .cons_zero_one ((ih t.length hlen_t t rfl).mp hr)
        · intro h
          cases h with
          | cons_one_zero ht =>
            refine ⟨1, ?_, 0, ?_, (ih t.length hlen_t t rfl).mpr ht⟩
              <;> simp [twoPairsAltPartialDFA]
          | cons_zero_one ht =>
            refine ⟨2, ?_, 0, ?_, (ih t.length hlen_t t rfl).mpr ht⟩
              <;> simp [twoPairsAltPartialDFA]
  exact haux w.length w rfl

/-- `twoPairsAltLang p hp` is a regular language over `Fin p`. -/
theorem isRegular_twoPairsAltLang (p : ℕ) (hp : 2 ≤ p) :
    (twoPairsAltLang p hp).IsRegular := by
  have heq : (twoPairsAltPartialDFA p hp).accepts = twoPairsAltLang p hp := by
    ext w
    simp only [PartialDFA.mem_accepts_iff, twoPairsAltPartialDFA, Set.mem_singleton_iff,
      exists_eq_left]
    exact reaches_twoPairsAltPartialDFA_zero_iff p hp w
  rw [← heq]; exact PartialDFA.isRegular_accepts _

private lemma twoPairsAltWord_reverse {p : ℕ} {hp : 2 ≤ p} {w : List (Fin p)}
    (hw : TwoPairsAltWord p hp w) : TwoPairsAltWord p hp w.reverse := by
  induction hw with
  | nil => exact .nil
  | @cons_one_zero t _ ih => simpa using twoPairsAltWord_append ih (.cons_zero_one .nil)
  | @cons_zero_one t _ ih => simpa using twoPairsAltWord_append ih (.cons_one_zero .nil)

private def twoPairsAltOddPartialDFA (p : ℕ) (_hp : 2 ≤ p) :
    PartialDFA (Fin 3) (Fin 1 → Fin p) where
  step
    | 0, a => if (a 0).val = 1 then some 1 else if (a 0).val = 0 then some 2 else none
    | 1, a => if (a 0).val = 0 then some 0 else none
    | 2, a => if (a 0).val = 1 then some 0 else none
  start := 0
  accept := {1}

private def twoPairsAltPadPartialDFA (p : ℕ) (_hp : 2 ≤ p) :
    PartialDFA (Fin 4) (Fin 1 → Fin p) where
  step
    | 0, a => if (a 0).val = 1 then some 1 else if (a 0).val = 0 then some 2 else none
    | 1, a => if (a 0).val = 0 then some 0 else none
    | 2, a => if (a 0).val = 1 then some 0 else if (a 0).val = 0 then some 3 else none
    | 3, a => if (a 0).val = 0 then some 3 else none
  start := 0
  accept := {0, 2, 3}

private lemma mem_twoPairsAltOddPartialDFA_accepts_iff (p : ℕ) (hp : 2 ≤ p)
    (w : List (Fin 1 → Fin p)) :
    w ∈ (twoPairsAltOddPartialDFA p hp).accepts ↔
      ∃ v : List (Fin p), TwoPairsAltWord p hp v ∧ w.map (· 0) = v ++ [⟨1, by omega⟩] := by
  let A := twoPairsAltOddPartialDFA p hp
  have haux : ∀ (n : ℕ) (u : List (Fin 1 → Fin p)), u.length = n →
      (A.Reaches 0 u 1 ↔
        ∃ v : List (Fin p), TwoPairsAltWord p hp v ∧ u.map (· 0) = v ++ [⟨1, by omega⟩]) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hlen
      rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
      · constructor
        · intro h; cases h
        · rintro ⟨v, _, h⟩; cases v <;> simp at h
      · simp only [PartialDFA.reaches_cons, PartialDFA.reaches_nil, List.map_cons, List.map_nil]
        constructor
        · rintro ⟨s, hs, rfl⟩
          dsimp only [A, twoPairsAltOddPartialDFA] at hs
          split_ifs at hs with ha1 ha0
          · have ha_eq : a 0 = ⟨1, by omega⟩ := Fin.ext ha1; exact ⟨[], .nil, by simp [ha_eq]⟩
          · cases hs
        · rintro ⟨v, hv, h⟩
          cases hv with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, and_true] at h
            refine ⟨1, ?_, rfl⟩; simp [A, twoPairsAltOddPartialDFA, h]
          | cons_one_zero _ => simp at h
          | cons_zero_one _ => simp at h
      · rw [PartialDFA.reaches_cons]
        have hlen_t : t.length < n := by simp only [List.length_cons] at hlen; omega
        constructor
        · rintro ⟨s, hs, s', hs', hr⟩
          dsimp only [A, twoPairsAltOddPartialDFA] at hs
          split_ifs at hs with ha1 ha0
          · cases hs; dsimp only [A, twoPairsAltOddPartialDFA] at hs'
            split_ifs at hs' with hb0
            · cases hs'
              obtain ⟨v, hv, htv⟩ := (ih t.length hlen_t t rfl).mp hr
              have ha_eq : a 0 = ⟨1, by omega⟩ := Fin.ext ha1
              have hb_eq : b 0 = ⟨0, by omega⟩ := Fin.ext hb0
              exact ⟨⟨1, by omega⟩ :: ⟨0, by omega⟩ :: v, .cons_one_zero hv,
                by simp [ha_eq, hb_eq, htv]⟩
          · cases hs; dsimp only [A, twoPairsAltOddPartialDFA] at hs'
            split_ifs at hs' with hb1
            · cases hs'
              obtain ⟨v, hv, htv⟩ := (ih t.length hlen_t t rfl).mp hr
              have ha_eq : a 0 = ⟨0, by omega⟩ := Fin.ext ha0
              have hb_eq : b 0 = ⟨1, by omega⟩ := Fin.ext hb1
              exact ⟨⟨0, by omega⟩ :: ⟨1, by omega⟩ :: v, .cons_zero_one hv,
                by simp [ha_eq, hb_eq, htv]⟩
        · rintro ⟨v, hv, h⟩
          cases hv with
          | nil => simp at h
          | @cons_one_zero v' hv' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            obtain ⟨ha, hb, htv⟩ := h
            refine ⟨1, ?_, 0, ?_, (ih t.length hlen_t t rfl).mpr ⟨v', hv', htv⟩⟩
              <;> simp [A, twoPairsAltOddPartialDFA, ha, hb]
          | @cons_zero_one v' hv' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            obtain ⟨ha, hb, htv⟩ := h
            refine ⟨2, ?_, 0, ?_, (ih t.length hlen_t t rfl).mpr ⟨v', hv', htv⟩⟩
              <;> simp [A, twoPairsAltOddPartialDFA, ha, hb]
  simp only [PartialDFA.mem_accepts_iff]
  change (∃ qf ∈ ({1} : Set (Fin 3)), A.Reaches 0 w qf) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  exact haux w.length w rfl

private lemma mem_twoPairsAltPadPartialDFA_accepts_iff (p : ℕ) (hp : 2 ≤ p)
    (w : List (Fin 1 → Fin p)) :
    w ∈ (twoPairsAltPadPartialDFA p hp).accepts ↔
      ∃ (v z : List (Fin p)), TwoPairsAltWord p hp v ∧ (∀ d ∈ z, d.val = 0) ∧
        w.map (· 0) = v ++ z := by
  let A := twoPairsAltPadPartialDFA p hp
  have hreach3 : ∀ t : List (Fin 1 → Fin p),
      (∃ qf ∈ ({0, 2, 3} : Set (Fin 4)), A.Reaches 3 t qf) ↔
        ∀ d ∈ t.map (· 0), d.val = 0 := by
    intro t; induction t with
    | nil => simp [A]
    | cons a t ih =>
      simp only [A, PartialDFA.reaches_cons, List.map_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨qf, hqf, s, hs, hr⟩
        dsimp only [twoPairsAltPadPartialDFA] at hs
        split_ifs at hs with ha0
        · cases hs; exact ⟨ha0, ih.mp ⟨qf, hqf, hr⟩⟩
      · rintro ⟨ha0, hall⟩
        obtain ⟨qf, hqf, hr⟩ := ih.mpr hall
        exact ⟨qf, hqf, 3, by simp [twoPairsAltPadPartialDFA, ha0], hr⟩
  have haux : ∀ (n : ℕ) (u : List (Fin 1 → Fin p)), u.length = n →
      ((∃ qf ∈ ({0, 2, 3} : Set (Fin 4)), A.Reaches 0 u qf) ↔
        ∃ (v z : List (Fin p)), TwoPairsAltWord p hp v ∧ (∀ d ∈ z, d.val = 0) ∧
          u.map (· 0) = v ++ z) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hlen
      rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
      · constructor
        · intro _; exact ⟨[], [], .nil, by simp, rfl⟩
        · intro _; exact ⟨0, by simp, rfl⟩
      · simp only [PartialDFA.reaches_cons, PartialDFA.reaches_nil, List.map_cons, List.map_nil]
        constructor
        · rintro ⟨qf, hqf, s, hs, rfl⟩
          dsimp only [A, twoPairsAltPadPartialDFA] at hs
          split_ifs at hs with ha1 ha0
          · cases hs; simp at hqf
          · cases hs; exact ⟨[], [a 0], .nil, by simp [ha0], rfl⟩
        · rintro ⟨v, z, hv, hz, h⟩
          cases hv with
          | nil =>
            simp only [List.nil_append] at h; rw [← h] at hz
            have ha0 : (a 0).val = 0 := hz (a 0) List.mem_cons_self
            exact ⟨2, by simp, 2, by simp [A, twoPairsAltPadPartialDFA, ha0], rfl⟩
          | cons_one_zero _ => simp at h
          | cons_zero_one _ => simp at h
      · simp only [A, PartialDFA.reaches_cons]
        have hlen_t : t.length < n := by simp only [List.length_cons] at hlen; omega
        constructor
        · rintro ⟨qf, hqf, s, hs, s', hs', hr⟩
          dsimp only [twoPairsAltPadPartialDFA] at hs
          split_ifs at hs with ha1 ha0
          · cases hs; dsimp only [twoPairsAltPadPartialDFA] at hs'
            split_ifs at hs' with hb0
            · cases hs'
              obtain ⟨v, z, hv, hz, htv⟩ := (ih t.length hlen_t t rfl).mp ⟨qf, hqf, hr⟩
              have ha_eq : a 0 = ⟨1, by omega⟩ := Fin.ext ha1
              have hb_eq : b 0 = ⟨0, by omega⟩ := Fin.ext hb0
              exact ⟨⟨1, by omega⟩ :: ⟨0, by omega⟩ :: v, z, .cons_one_zero hv, hz,
                by simp [ha_eq, hb_eq, htv]⟩
          · cases hs; dsimp only [twoPairsAltPadPartialDFA] at hs'
            split_ifs at hs' with hb1 hb0
            · cases hs'
              obtain ⟨v, z, hv, hz, htv⟩ := (ih t.length hlen_t t rfl).mp ⟨qf, hqf, hr⟩
              have ha_eq : a 0 = ⟨0, by omega⟩ := Fin.ext ha0
              have hb_eq : b 0 = ⟨1, by omega⟩ := Fin.ext hb1
              exact ⟨⟨0, by omega⟩ :: ⟨1, by omega⟩ :: v, z, .cons_zero_one hv, hz,
                by simp [ha_eq, hb_eq, htv]⟩
            · cases hs'
              have hall := (hreach3 t).mp ⟨qf, hqf, hr⟩
              refine ⟨[], a 0 :: b 0 :: t.map (· 0), .nil, ?_, rfl⟩
              intro d hd; simp only [List.mem_cons] at hd
              rcases hd with rfl | rfl | hd
              · exact ha0
              · exact hb0
              · exact hall d hd
        · rintro ⟨v, z, hv, hz, h⟩
          cases hv with
          | nil =>
            simp only [List.nil_append] at h; rw [← h] at hz
            have ha0 : (a 0).val = 0 := hz (a 0) (by simp)
            have hb0 : (b 0).val = 0 := hz (b 0) (by simp)
            obtain ⟨qf, hqf, hr⟩ := (hreach3 t).mpr fun d hd ↦ hz d (by simp [hd])
            refine ⟨qf, hqf, 2, ?_, 3, ?_, hr⟩ <;> simp [twoPairsAltPadPartialDFA, ha0, hb0]
          | @cons_one_zero v' hv' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            obtain ⟨ha, hb, htv⟩ := h
            obtain ⟨qf, hqf, hr⟩ := (ih t.length hlen_t t rfl).mpr ⟨v', z, hv', hz, htv⟩
            refine ⟨qf, hqf, 1, ?_, 0, ?_, hr⟩ <;> simp [twoPairsAltPadPartialDFA, ha, hb]
          | @cons_zero_one v' hv' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            obtain ⟨ha, hb, htv⟩ := h
            obtain ⟨qf, hqf, hr⟩ := (ih t.length hlen_t t rfl).mpr ⟨v', z, hv', hz, htv⟩
            refine ⟨qf, hqf, 2, ?_, 0, ?_, hr⟩ <;> simp [twoPairsAltPadPartialDFA, ha, hb]
  exact haux w.length w rfl

private lemma eq_append_replicate_zero_of_evalDigitsWord_eq {p : ℕ} (hp : 2 ≤ p)
    {w₁ w₂ : List (Fin p)} (heq : Nat.evalDigitsWord p w₁ = Nat.evalDigitsWord p w₂)
    (hno_lead : w₂.reverse = [] ∨ ∃ c t, w₂.reverse = c :: t ∧ c.val ≠ 0) :
    ∃ k : ℕ, w₁ = w₂ ++ List.replicate k ⟨0, by omega⟩ := by
  have hp0 : 0 < p := by omega
  let z0 : Fin p := ⟨0, hp0⟩
  have hmsd : evalWordMSD p w₁.reverse = evalWordMSD p w₂.reverse := by
    simp only [evalWordMSD_eq_evalDigitsWord_reverse, List.reverse_reverse]; exact heq
  have hlen_le : w₂.length ≤ w₁.length := by
    rcases hno_lead with hnil | ⟨c, t, hcons, hc_ne⟩
    · simp [List.reverse_eq_nil_iff.mp hnil]
    · by_contra hlt; rw [not_le] at hlt
      have h1 : evalWordMSD p w₁.reverse < p ^ w₁.length := by
        simpa using evalWordMSD_lt_pow hp w₁.reverse
      have h2 : p ^ w₁.length ≤ evalWordMSD p w₂.reverse := by
        have ht_len : t.length = w₂.length - 1 := by
          have := congrArg List.length hcons
          simp only [List.length_reverse, List.length_cons] at this; omega
        rw [hcons, evalWordMSD_cons]
        have hpos : 1 ≤ c.val := Nat.pos_of_ne_zero hc_ne
        have hpow : p ^ w₁.length ≤ p ^ t.length := Nat.pow_le_pow_right hp0 (by omega)
        have hmul : 1 * p ^ t.length ≤ c.val * p ^ t.length := Nat.mul_le_mul_right _ hpos
        omega
      omega
  have hpad_eq : w₁.reverse = List.replicate (w₁.length - w₂.length) z0 ++ w₂.reverse := by
    apply evalWordMSD_injective_of_length_eq hp
    · simp only [List.length_append, List.length_replicate, List.length_reverse]; omega
    · have : NeZero p := ⟨by omega⟩; have hz_eq : z0 = 0 := rfl
      rw [hz_eq, evalWordMSD_replicate_zero_append, hmsd]
  refine ⟨w₁.length - w₂.length, ?_⟩
  simpa [List.reverse_append, List.reverse_replicate] using congrArg List.reverse hpad_eq

/-- `evalLangMSD p (twoPairsAltLang p hp)` is `p`-recognizable and hence lies in `definableBA p`. -/
theorem mem_definableBA_evalLangMSD_twoPairsAltLang {p : ℕ} (hp : 2 ≤ p) :
    evalLangMSD p (twoPairsAltLang p hp) ∈ definableBA p := by
  rw [mem_definableBA_iff_isPRecognizable hp, Nat.isPRecognizable_def]
  have hp0 : 0 < p := by omega
  let L_tot : Language (Fin 1 → Fin p) :=
    (twoPairsAltPadPartialDFA p hp).accepts + (twoPairsAltOddPartialDFA p hp).accepts
  obtain ⟨σ, hfin, A, hA⟩ :=
    Language.IsRegular.add (PartialDFA.isRegular_accepts (twoPairsAltPadPartialDFA p hp))
      (PartialDFA.isRegular_accepts (twoPairsAltOddPartialDFA p hp))
  refine ⟨σ, hfin, A, ?_⟩
  rw [hA]; ext w
  change w ∈ (twoPairsAltPadPartialDFA p hp).accepts ∨
    w ∈ (twoPairsAltOddPartialDFA p hp).accepts ↔
      Nat.evalTupleWord p w 0 ∈ evalLangMSD p (twoPairsAltLang p hp)
  rw [mem_twoPairsAltPadPartialDFA_accepts_iff, mem_twoPairsAltOddPartialDFA_accepts_iff,
    mem_evalLangMSD_iff]
  simp only [Nat.evalTupleWord_def]
  have hz_eval : ∀ z : List (Fin p), (∀ d ∈ z, d.val = 0) → Nat.evalDigitsWord p z = 0 := by
    intro z hz; induction z with
    | nil => rfl
    | cons c t iht =>
      rw [Nat.evalDigitsWord_cons, hz c List.mem_cons_self,
        iht fun d hd ↦ hz d (List.mem_cons_of_mem c hd)]
      simp
  constructor
  · rintro (⟨v, z, hv, hz, hw_eq⟩ | ⟨v, hv, hw_eq⟩)
    · refine ⟨v.reverse, twoPairsAltWord_reverse hv, ?_⟩
      rw [hw_eq, Nat.evalDigitsWord_append, hz_eval z hz, Nat.mul_zero, Nat.add_zero,
        evalDigitsWord_eq_evalWordMSD_reverse]
    · refine ⟨⟨0, hp0⟩ :: ⟨1, by omega⟩ :: v.reverse,
        .cons_zero_one (twoPairsAltWord_reverse hv), ?_⟩
      rw [evalWordMSD_cons, evalWordMSD_cons, hw_eq, Nat.evalDigitsWord_append,
        evalDigitsWord_eq_evalWordMSD_reverse]
      simp [Nat.add_comm]
  · rintro ⟨v, hv, hev⟩
    cases hv with
    | nil =>
      left
      obtain ⟨k, hk⟩ := eq_append_replicate_zero_of_evalDigitsWord_eq hp
        (w₁ := w.map (· 0)) (w₂ := []) (by simpa using hev.symm) (Or.inl rfl)
      refine ⟨[], List.replicate k ⟨0, hp0⟩, .nil, ?_, hk⟩
      intro d hd; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd; rfl
    | @cons_one_zero t ht =>
      left
      let v₀ : List (Fin p) := ⟨1, by omega⟩ :: ⟨0, hp0⟩ :: t
      have hno : v₀.reverse.reverse = [] ∨
          ∃ c r, v₀.reverse.reverse = c :: r ∧ c.val ≠ 0 :=
        Or.inr ⟨⟨1, by omega⟩, ⟨0, hp0⟩ :: t, by simp [v₀], by simp⟩
      obtain ⟨k, hk⟩ := eq_append_replicate_zero_of_evalDigitsWord_eq hp
        (w₁ := w.map (· 0)) (w₂ := v₀.reverse)
        (by rw [hev.symm, evalDigitsWord_eq_evalWordMSD_reverse, List.reverse_reverse]) hno
      refine ⟨v₀.reverse, List.replicate k ⟨0, hp0⟩,
        twoPairsAltWord_reverse (.cons_one_zero ht), ?_, hk⟩
      intro d hd; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd; rfl
    | @cons_zero_one t ht =>
      let v₁ : List (Fin p) := ⟨1, by omega⟩ :: t
      have hev₁ : Nat.evalDigitsWord p (w.map (· 0)) = evalWordMSD p v₁ := by
        rw [← hev, evalWordMSD_cons]; simp [v₁]
      have hno : v₁.reverse.reverse = [] ∨
          ∃ c r, v₁.reverse.reverse = c :: r ∧ c.val ≠ 0 :=
        Or.inr ⟨⟨1, by omega⟩, t, by simp [v₁], by simp⟩
      obtain ⟨k, hk⟩ := eq_append_replicate_zero_of_evalDigitsWord_eq hp
        (w₁ := w.map (· 0)) (w₂ := v₁.reverse)
        (by rw [hev₁, evalDigitsWord_eq_evalWordMSD_reverse, List.reverse_reverse]) hno
      cases k with
      | zero => right; refine ⟨t.reverse, twoPairsAltWord_reverse ht, by simpa [v₁] using hk⟩
      | succ k' =>
        left
        have hrev_eq : (⟨0, hp0⟩ :: ⟨1, by omega⟩ :: t).reverse =
            v₁.reverse ++ [⟨0, hp0⟩] := by simp [v₁]
        refine ⟨(⟨0, hp0⟩ :: ⟨1, by omega⟩ :: t).reverse, List.replicate k' ⟨0, hp0⟩,
          twoPairsAltWord_reverse (.cons_zero_one ht), ?_, ?_⟩
        · intro d hd; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd; rfl
        · rw [hrev_eq, List.append_assoc, List.singleton_append, ← List.replicate_succ]; exact hk

private lemma ncard_twoPairsAltWord_length (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    {w : List (Fin p) | TwoPairsAltWord p hp w ∧ w.length = 2 * k}.ncard = 2 ^ k := by
  induction k with
  | zero =>
    have hset : {w : List (Fin p) | TwoPairsAltWord p hp w ∧ w.length = 0} = {[]} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨.nil, rfl⟩⟩
    rw [hset, Set.ncard_singleton]; rfl
  | succ k ih =>
    let f10 : List (Fin p) → List (Fin p) := fun w ↦ ⟨1, by omega⟩ :: ⟨0, by omega⟩ :: w
    let f01 : List (Fin p) → List (Fin p) := fun w ↦ ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: w
    let S_k := {w : List (Fin p) | TwoPairsAltWord p hp w ∧ w.length = 2 * k}
    have hfin_k : S_k.Finite := finite_setOf_length_eq hp (2 * k) _
    have hunion : {w : List (Fin p) | TwoPairsAltWord p hp w ∧ w.length = 2 * (k + 1)} =
        f10 '' S_k ∪ f01 '' S_k := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, f10, f01, S_k]
      refine ⟨fun ⟨hw, hlen⟩ ↦ ?_, ?_⟩
      · cases hw with
        | nil => simp at hlen
        | @cons_one_zero t ht => left; exact ⟨t, ⟨ht, by simp at hlen; omega⟩, rfl⟩
        | @cons_zero_one t ht => right; exact ⟨t, ⟨ht, by simp at hlen; omega⟩, rfl⟩
      · rintro (⟨t, ⟨ht, hlen⟩, rfl⟩ | ⟨t, ⟨ht, hlen⟩, rfl⟩)
        · exact ⟨.cons_one_zero ht, by simp [hlen]; omega⟩
        · exact ⟨.cons_zero_one ht, by simp [hlen]; omega⟩
    have hdisj : Disjoint (f10 '' S_k) (f01 '' S_k) := by
      rw [Set.disjoint_left]; rintro _ ⟨w₁, _, rfl⟩ ⟨w₂, _, h⟩
      have h0 := congrArg Fin.val (List.cons.inj h).1; dsimp only [f10, f01] at h0; simp at h0
    have hinj1 : Function.Injective f10 := fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2
    have hinj2 : Function.Injective f01 := fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2
    rw [hunion, Set.ncard_union_eq hdisj (hfin_k.image _) (hfin_k.image _),
      hinj1.injOn.ncard_image, hinj2.injOn.ncard_image, ih, pow_succ']; omega

/-- Exact bit-length density of $M_p = \llbracket (10 \mid 01)^* \rrbracket_p$ at odd bit-lengths
$n = 2k + 1$: $d_{M_p}(2k + 1) = 2^k$ (`2 ≤ p`). -/
theorem bitLengthCount_evalLangMSD_twoPairsAltLang_odd {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    bitLengthCount p (evalLangMSD p (twoPairsAltLang p hp)) (2 * k + 1) = 2 ^ k := by
  have hp0 : 0 < p := by omega
  let S_k := {t : List (Fin p) | TwoPairsAltWord p hp t ∧ t.length = 2 * k}
  let emb : List (Fin p) → ℕ := fun t ↦ evalWordMSD p (⟨0, hp0⟩ :: ⟨1, by omega⟩ :: t)
  have hfin_k : S_k.Finite := finite_setOf_length_eq hp (2 * k) _
  have hinj : S_k.InjOn emb := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    dsimp only [emb] at heq
    have hinj' := evalWordMSD_injective_of_length_eq hp (by simp [ht₁.2, ht₂.2]) heq
    exact (List.cons.inj (List.cons.inj hinj').2).2
  have heq_set :
      evalLangMSD p (twoPairsAltLang p hp) ∩ Set.Ico (p ^ (2 * k + 1 - 1)) (p ^ (2 * k + 1)) =
        emb '' S_k := by
    ext x
    simp only [Set.mem_inter_iff, twoPairsAltLang, Set.mem_ofPred_eq,
      Set.mem_Ico, Nat.add_sub_cancel, Set.mem_image, S_k, emb]
    constructor
    · rintro ⟨⟨w, hw_alt, rfl⟩, hxlo, hxhi⟩
      obtain ⟨m, hm⟩ := twoPairsAltWord_length_even hw_alt
      cases hw_alt with
      | nil => rw [evalWordMSD_nil] at hxlo; have := Nat.one_le_pow (2 * k) p hp0; omega
      | @cons_one_zero t ht =>
        have hlen_t : t.length + 2 = 2 * m := by simpa using hm
        have heval_w : evalWordMSD p (⟨1, by omega⟩ :: ⟨0, hp0⟩ :: t) =
            1 * p ^ (t.length + 1) + (0 * p ^ t.length + evalWordMSD p t) := by
          rw [evalWordMSD_cons, evalWordMSD_cons]; simp
        have hlt_t : evalWordMSD p t < p ^ t.length := evalWordMSD_lt_pow hp t
        have hm_eq : m = k + 1 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hpow_le : p ^ (2 * m) ≤ p ^ (2 * k) := Nat.pow_le_pow_right hp0 (by omega)
            have hw_lt : evalWordMSD p (⟨1, by omega⟩ :: ⟨0, hp0⟩ :: t) < p ^ (2 * m) :=
              hm ▸ evalWordMSD_lt_pow hp _
            omega
          · have : p ^ (2 * k + 1) ≤ p ^ (t.length + 1) := Nat.pow_le_pow_right hp0 (by omega)
            omega
        have : p ^ (2 * k + 1) ≤ p ^ (t.length + 1) := Nat.pow_le_pow_right hp0 (by omega)
        omega
      | @cons_zero_one t ht =>
        have hlen_t : t.length + 2 = 2 * m := by simpa using hm
        have heval_w : evalWordMSD p (⟨0, hp0⟩ :: ⟨1, by omega⟩ :: t) =
            0 * p ^ (t.length + 1) + (1 * p ^ t.length + evalWordMSD p t) := by
          rw [evalWordMSD_cons, evalWordMSD_cons]; simp
        have hlt_t : evalWordMSD p t < p ^ t.length := evalWordMSD_lt_pow hp t
        have hm_eq : m = k + 1 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hpow_le : p ^ (2 * m) ≤ p ^ (2 * k) := Nat.pow_le_pow_right hp0 (by omega)
            have hw_lt : evalWordMSD p (⟨0, hp0⟩ :: ⟨1, by omega⟩ :: t) < p ^ (2 * m) :=
              hm ▸ evalWordMSD_lt_pow hp _
            omega
          · have : p ^ (2 * k + 1) ≤ p ^ t.length := Nat.pow_le_pow_right hp0 (by omega)
            omega
        exact ⟨t, ⟨ht, by omega⟩, rfl⟩
    · rintro ⟨t, ⟨ht_alt, ht_len⟩, rfl⟩
      refine ⟨⟨⟨0, hp0⟩ :: ⟨1, by omega⟩ :: t, .cons_zero_one ht_alt, rfl⟩, ?_, ?_⟩
      · rw [evalWordMSD_cons, evalWordMSD_cons, ht_len]; simp
      · have hlt_t : evalWordMSD p t < p ^ (2 * k) := ht_len ▸ evalWordMSD_lt_pow hp t
        rw [evalWordMSD_cons, evalWordMSD_cons, ht_len, pow_succ']
        have h2 : 2 * p ^ (2 * k) ≤ p * p ^ (2 * k) := Nat.mul_le_mul_right _ hp
        simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]; omega
  rw [bitLengthCount_def, heq_set, hinj.ncard_image]; exact ncard_twoPairsAltWord_length p hp k

private lemma bitLengthCount_evalLangMSD_twoPairsAltLang_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    bitLengthCount p (evalLangMSD p (twoPairsAltLang p hp)) n ≤ 2 ^ (n / 2) := by
  have hp0 : 0 < p := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hsub : evalLangMSD p (twoPairsAltLang p hp) ∩ Set.Ico (p ^ 0) (p ^ 0) = ∅ := by ext x; simp
    rw [bitLengthCount_def, hsub, Set.ncard_empty]; exact Nat.zero_le _
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk_pos : 1 ≤ k := by omega
      let S_k := {w : List (Fin p) | TwoPairsAltWord p hp w ∧ w.length = 2 * k}
      have hsub : evalLangMSD p (twoPairsAltLang p hp) ∩ Set.Ico (p ^ (k + k - 1)) (p ^ (k + k)) ⊆
          evalWordMSD p '' S_k := by
        rintro x ⟨⟨w, hw_alt, rfl⟩, hxlo, hxhi⟩
        obtain ⟨m, hm⟩ := twoPairsAltWord_length_even hw_alt
        have hm_eq : m = k := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hw_lt : evalWordMSD p w < p ^ (2 * m) := hm ▸ evalWordMSD_lt_pow hp w
            have hpow_le : p ^ (2 * m) ≤ p ^ (k + k - 1) := Nat.pow_le_pow_right hp0 (by omega)
            omega
          · cases hw_alt with
            | nil => simp at hm; omega
            | @cons_one_zero t ht =>
              have hlen_t : t.length + 2 = 2 * m := by simpa using hm
              rw [evalWordMSD_cons, evalWordMSD_cons] at hxhi; simp at hxhi
              have : p ^ (k + k) ≤ p ^ (t.length + 1) := Nat.pow_le_pow_right hp0 (by omega)
              omega
            | @cons_zero_one t ht =>
              have hlen_t : t.length + 2 = 2 * m := by simpa using hm
              rw [evalWordMSD_cons, evalWordMSD_cons] at hxhi; simp at hxhi
              have : p ^ (k + k) ≤ p ^ t.length := Nat.pow_le_pow_right hp0 (by omega)
              omega
        exact ⟨w, ⟨hw_alt, by omega⟩, rfl⟩
      have hfin_k : S_k.Finite := finite_setOf_length_eq hp (2 * k) _
      calc bitLengthCount p (evalLangMSD p (twoPairsAltLang p hp)) (k + k)
          ≤ (evalWordMSD p '' S_k).ncard := Set.ncard_le_ncard hsub (hfin_k.image _)
        _ ≤ S_k.ncard := Set.ncard_image_le hfin_k
        _ = 2 ^ k := ncard_twoPairsAltWord_length p hp k
        _ = 2 ^ ((k + k) / 2) := by congr 1; omega
    · exact (bitLengthCount_evalLangMSD_twoPairsAltLang_odd hp k).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))

private lemma sq_succ_le_two_pow (m : ℕ) : (m + 1) ^ 2 ≤ 2 ^ (m + 2) := by
  have hlin : ∀ t : ℕ, 2 * t + 3 ≤ 2 ^ (t + 2) := fun t ↦ by
    induction t with | zero => decide | succ t iht => rw [pow_succ']; omega
  induction m with
  | zero => decide
  | succ m ihm =>
    have h1 := hlin m; have h2 : (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + (2 * m + 3) := by ring
    have hpow : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) + 2 ^ (m + 2) := by rw [pow_succ']; ring
    rw [h2, hpow]; omega

private lemma pow_two_gt_mul_pow (c C : ℕ) : ∃ k : ℕ, C * (2 * k + 2) ^ c < 2 ^ k := by
  let d : ℕ := c + 1; let e₀ : ℕ := (C + 2) * d; let e : ℕ := e₀ + 3; let k : ℕ := 2 ^ e
  refine ⟨k, ?_⟩
  have hk_le : 2 * k + 2 ≤ 2 ^ (e + 2) := by
    dsimp only [k]; have he_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    calc 2 * 2 ^ e + 2 ≤ 4 * 2 ^ e := by omega
      _ = 2 ^ (e + 2) := by rw [pow_succ', pow_succ']; ring
  have hpow1 : C * (2 * k + 2) ^ c ≤ 2 ^ ((e + 2) * d) := by
    have hC : C ≤ 2 ^ (e + 2) :=
      (show C ≤ e + 2 by dsimp only [e, e₀, d]; nlinarith).trans
        (Nat.lt_pow_self (by decide : 1 < 2)).le
    calc C * (2 * k + 2) ^ c
        ≤ 2 ^ (e + 2) * (2 ^ (e + 2)) ^ c := Nat.mul_le_mul hC (Nat.pow_le_pow_left hk_le c)
      _ = (2 ^ (e + 2)) ^ (c + 1) := by rw [pow_succ']; ring
      _ = 2 ^ ((e + 2) * d) := by rw [← pow_mul]
  have hexp_lt : (e + 2) * d < k := by
    have hquad : (e + 2) * d ≤ (e₀ + 1) ^ 2 := by
      have hd_pos : 1 ≤ d := by dsimp only [d]; omega
      have he0_ge : 2 * d ≤ e₀ := by dsimp only [e₀]; nlinarith
      dsimp only [e]; nlinarith
    calc (e + 2) * d ≤ (e₀ + 1) ^ 2 := hquad
      _ ≤ 2 ^ (e₀ + 2) := sq_succ_le_two_pow e₀
      _ < 2 ^ e := Nat.pow_lt_pow_right (by decide) (by dsimp only [e]; omega)
  exact hpow1.trans_lt (Nat.pow_lt_pow_right (by decide) hexp_lt)

/-- The bit-length density of $M_p = \llbracket (10 \mid 01)^* \rrbracket_p$ exhibits intermediate
growth (`2 ≤ p`): it exceeds every polynomial $C (n + 1)^c$ infinitely often while remaining
$O(2^{n/2}) = o(p^n)$. -/
theorem intermediate_growth_evalLangMSD_twoPairsAltLang {p : ℕ} (hp : 2 ≤ p) :
    let M := evalLangMSD p (twoPairsAltLang p hp)
    (∀ (c C : ℕ), ∃ n : ℕ, C * (n + 1) ^ c < bitLengthCount p M n) ∧
    (∀ c : ℚ, 0 < c → ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n →
      (bitLengthCount p M n : ℚ) < c * (p : ℚ) ^ n) := by
  intro M; constructor
  · intro c C; obtain ⟨k, hk⟩ := pow_two_gt_mul_pow c C
    refine ⟨2 * k + 1, ?_⟩
    have heq_n : (2 * k + 1) + 1 = 2 * k + 2 := by omega
    rw [heq_n, bitLengthCount_evalLangMSD_twoPairsAltLang_odd hp k]; exact hk
  · intro c hc
    let K : ℕ := ((1 / c).num.natAbs) + 2
    have hK : (1 / 2 : ℚ) ^ K < c := by
      set Q0 : ℚ := 1 / c
      have hK_lt : 1 / c < (2 : ℚ) ^ K := by
        have h1 : (K : ℚ) ≤ (2 ^ K : ℕ) := Nat.cast_le.mpr (Nat.lt_pow_self (by decide : 1 < 2)).le
        have h2 : 1 / c < (K : ℚ) :=
          (rat_le_natAbs_num Q0).trans_lt (by exact_mod_cast (by dsimp only [K, Q0]; omega))
        push_cast at h1; exact h2.trans_le h1
      have hmul := mul_lt_mul_of_pos_left hK_lt hc; rw [mul_div_cancel₀ _ hc.ne'] at hmul
      have hpos_pow : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
      have hdiv := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hpos_pow)
      rw [one_mul, mul_assoc, mul_inv_cancel₀ hpos_pow.ne', mul_one, ← inv_pow] at hdiv
      rwa [one_div]
    refine ⟨2 * K, fun n hn ↦ ?_⟩
    have hle_Q : (bitLengthCount p M n : ℚ) ≤ (2 : ℚ) ^ (n / 2) := by
      exact_mod_cast bitLengthCount_evalLangMSD_twoPairsAltLang_le hp n
    have hpow_half : (1 / 2 : ℚ) ^ (n / 2) < c :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : K ≤ n / 2)).trans_lt hK
    have h1_lt : 1 < c * (2 : ℚ) ^ (n / 2) := by
      have hm := mul_lt_mul_of_pos_right hpow_half (by positivity : (0 : ℚ) < (2 : ℚ) ^ (n / 2))
      have hcancel : (1 / 2 : ℚ) ^ (n / 2) * (2 : ℚ) ^ (n / 2) = 1 := by rw [← mul_pow]; norm_num
      rwa [hcancel] at hm
    have h2_lt : (2 : ℚ) ^ (n / 2) < c * ((2 : ℚ) ^ (n / 2) * (2 : ℚ) ^ (n / 2)) := by
      have hm := mul_lt_mul_of_pos_right h1_lt (by positivity : (0 : ℚ) < (2 : ℚ) ^ (n / 2))
      linarith
    have hsq_le_p : (2 : ℚ) ^ (n / 2) * (2 : ℚ) ^ (n / 2) ≤ (p : ℚ) ^ n := by
      rw [← pow_add]
      calc (2 : ℚ) ^ (n / 2 + n / 2) ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (p : ℚ) ^ n := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) n
    have hp_lt : c * ((2 : ℚ) ^ (n / 2) * (2 : ℚ) ^ (n / 2)) ≤ c * (p : ℚ) ^ n :=
      mul_le_mul_of_nonneg_left hsq_le_p hc.le
    linarith

/-- **Theorem 1** (`thm:main`, lines 505–510 of `main.tex`): for every base $p \ge 2$, the
$\Sigma_1$-definable subsets of $\mathbb{N}$ in base-$p$ Büchi arithmetic are strictly contained
in the full $\mathbf{BA}_p$-definable subsets of $\mathbb{N}$
($\Sigma_1\text{-}\mathbf{BA}_p \subsetneq \mathbf{BA}_p$). -/
theorem sigmaOneBA_ne_BA {p : ℕ} (hp : 2 ≤ p) :
    definableSigmaBA p 1 ≠ definableBA p := by
  intro heq
  obtain ⟨hsuper, hsub⟩ := intermediate_growth_evalLangMSD_twoPairsAltLang hp
  have hnot := not_mem_sigmaOneBA_of_intermediate_growth hp
    (evalLangMSD p (twoPairsAltLang p hp)) hsuper hsub
  rw [heq] at hnot; exact hnot (mem_definableBA_evalLangMSD_twoPairsAltLang hp)

end Papers.arxiv_2010_12892
