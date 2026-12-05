module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06253.AlphaBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Identity `β`, Order Bounds, KMM Sufficiency, and the Quadratic Upper Bound

This module completes Section 3 (except Theorem 3.12, proved in `PolyTimeOrder.lean`) and
Section 5 of A. N. Trahtman, *"Precise estimation on the order of local testability of
deterministic finite automaton"* (`arXiv:2011.06253`, LNCS 1436, 1998):

* `lemma_3_7` (**Lemma 3.7**, `main.tex:489-499`) and `corollary_3_7` (`main.tex:558-566`):
  absence of strongly simple (resp. simple) paths of length `k - 1` plus `xyx = xyxyx` implies `β`.
* `lemma_3_8` (**Lemma 3.8**, `main.tex:568-577`): absence of `SCC`-restricted paths of length
  `k - 1` plus `xyx = xyxyx` implies `xyxzx = xyxzxyx`.
* `theorem_3_9` (**Theorem 3.9**, `main.tex:599-608`): absence of simple paths of length `k - 1`
  implies `k`-testability.
* `lemma_5_1` (**Lemma 5.1**, `main.tex:788-794`): every simple path on `ΓΓ` of an `n`-state
  locally testable DFA has length at most `(n^2 - n) / 2 - 1`.
* `isLocallyTestableSemigroup_of_satisfiesKMM` and `isLocallyTestable_of_stronglyConnected_acyclic`:
  unconditional sufficiency converse of the Kim–McNaughton–McCloskey characterization (`[K89]`,
  `[K91]`), obtained directly by combining Lemma 5.1, Theorem 3.9, and Trahtman (1983).
* `theorem_3_10` (**Theorem 3.10**, `main.tex:619-632`), `theorem_3_11` (**Theorem 3.11**,
  `main.tex:634-642`), and `theorem_5_2` (**Theorem 5.2**, `main.tex:812-817`).
-/

public section

universe u v

namespace Papers.arxiv_2011_06253

variable {α : Type u} {Q : Type v}

/-! ## Helper Consequences of `xyx = xyxyx` -/

/-- Helper algebraic consequences `(4)` of `xyx = xyxyx` for `x ∈ S^{k-1}` (`k ≥ 2`). -/
theorem xyx_consequences {S : Type*} [Semigroup S] {d : ℕ}
    (hxyx : SatisfiesXYX (d + 2) S) {x : S} (hx : InSemigroupPower S (d + 1) x) (y z : S) :
    x * z * x = x * z * x * z * x ∧
    x * y * x * z * x = x * y * x * z * x * z * x ∧
    x * y * x * z * x = x * y * x * z * x * y * x * z * x := by
  have h1 : x * z * x = x * z * x * z * x := satisfiesXYX_add_two_iff.mp hxyx x hx z
  have h2 : x * y * x * z * x = x * y * x * z * x * z * x := by
    calc
      x * y * x * z * x = (x * y) * (x * z * x) := by simp [mul_assoc]
      _ = (x * y) * (x * z * x * z * x) := by conv_lhs => rw [h1]
      _ = x * y * x * z * x * z * x := by simp [mul_assoc]
  have h3 : x * y * x * z * x = x * y * x * z * x * y * x * z * x := by
    have := satisfiesXYX_add_two_iff.mp hxyx x hx (y * x * z)
    simpa [mul_assoc] using this
  exact ⟨h1, h2, h3⟩

/-- Split `(a * b).toFun p = some r` when `a` and `b` are multiplied via associativity. -/
private theorem mul_toFun_eq_bind {A : PartialDFA α Q}
    {s a b : PartialDFA.TransitionSemigroup A} (heq : s = a * b) (p : Q) :
    s.toFun p = (a.toFun p).bind b.toFun := by
  rw [heq, PartialDFA.TransitionSemigroup.mul_toFun]

/-! ## Lemma 3.7, Corollary of 3.7, and Lemma 3.8 -/

/-- **Lemma 3.7 (`main.tex:489-499`)** under `SatisfiesKMM A`: if `ΓΓ` has no strongly simple path
of length `k - 1` (`k ≥ 1`) and `S(A)` satisfies `xyx = xyxyx`, then `S(A)` satisfies `β`. -/
theorem lemma_3_7_of_satisfiesKMM {A : PartialDFA α Q} (hkmm : SatisfiesKMM A)
    {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsStronglySimplePath → Φ.length ≠ k - 1)
    (hxyx : SatisfiesXYX k (PartialDFA.TransitionSemigroup A)) :
    SatisfiesBeta k (PartialDFA.TransitionSemigroup A) := by
  have hkmm' := satisfiesKMM_iff.mp hkmm
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      have hall_scc : ∀ v : PartialDFA.TwoTupleNode A, A.InTwoTupleSCC v := by
        intro v
        by_contra hnot
        let Φ : PartialDFA.TwoTuplePath A := ⟨v, [], fun i hi => by
          have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
          subst hi0
          exact ⟨v.fst, v.snd, by simp, by simp, v.reaches⟩⟩
        have hΦ0 : Φ.length = 0 := by rw [Φ.length_eq]; rfl
        have hss : Φ.IsStronglySimplePath := by
          rw [PartialDFA.TwoTuplePath.isStronglySimplePath_iff]
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          rw [Φ.nodeAt_zero]
          exact hnot
        exact hno Φ hss hΦ0
      have hidem : ∀ x : PartialDFA.TransitionSemigroup A, x = x * x :=
        satisfiesXYX_one_iff.mp hxyx
      rw [satisfiesBeta_iff]
      intro xs hlen y z
      cases xs with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [betaTerm_nil]
        have hone : ∀ (p : Q) (u v : PartialDFA.TransitionSemigroup A) (r : Q),
            (u * v).toFun p = some r → A.OptReaches ((v * u).toFun p) (some r) := by
          intro p u v r hr
          have hprod : (u * v) * ((v * u) * (u * v)) = u * v := by
            calc
              (u * v) * ((v * u) * (u * v)) = u * (v * v) * (u * u) * v := by simp [mul_assoc]
              _ = u * v * u * v := by rw [← hidem v, ← hidem u]
              _ = (u * v) * (u * v) := by simp [mul_assoc]
              _ = u * v := (hidem (u * v)).symm
          have hr_vu : A.OptReaches ((v * u).toFun r) (some r) := by
            have h1 : ((v * u) * (u * v)).toFun r = some r := by
              have h2 := congrArg (fun s => s.toFun p) hprod
              rw [PartialDFA.TransitionSemigroup.mul_toFun, hr, Option.bind_some] at h2
              exact h2
            cases hvu : (v * u).toFun r with
            | none => rw [PartialDFA.TransitionSemigroup.mul_toFun, hvu] at h1; cases h1
            | some w =>
              rw [PartialDFA.TransitionSemigroup.mul_toFun, hvu, Option.bind_some] at h1
              rw [A.optReaches_some_some]
              exact A.reaches_of_action h1
          by_cases hpr : p = r
          · subst hpr; exact hr_vu
          · have hsr : A.StrictlyReaches p r :=
              (A.strictlyReaches_iff).mpr ⟨A.reaches_of_action hr, hpr⟩
            exact (hkmm'.2 (hall_scc ⟨p, r, hsr⟩) (v * u)).mpr hr_vu
        apply PartialDFA.TransitionSemigroup.ext
        funext p
        cases h1 : (y * z).toFun p with
        | none =>
          cases h2 : (z * y).toFun p with
          | none => rfl
          | some r₂ =>
            have hopt := hone p z y r₂ h2
            rw [h1] at hopt
            exact absurd hopt (A.optReaches_none_left _)
        | some r₁ =>
          have hopt1 := hone p y z r₁ h1
          cases h2 : (z * y).toFun p with
          | none =>
            rw [h2] at hopt1
            exact absurd hopt1 (A.optReaches_none_left _)
          | some r₂ =>
            rw [h2, A.optReaches_some_some] at hopt1
            have hopt2 := hone p z y r₂ h2
            rw [h1, A.optReaches_some_some] at hopt2
            have hscc : A.SameSCC r₁ r₂ := (A.sameSCC_iff).mpr ⟨hopt2, hopt1⟩
            congr 1
            by_contra hne
            have hsr : A.StrictlyReaches r₁ r₂ := (A.strictlyReaches_iff).mpr ⟨hopt2, hne⟩
            exact hkmm'.1 hscc hsr (hall_scc ⟨r₁, r₂, hsr⟩)
    | succ d =>
      rw [satisfiesBeta_iff_xyxzx (by omega)]
      intro x hx y z
      rcases inSemigroupPower_iff.mp hx with ⟨xs, hxs, hxs_len, rfl⟩
      let x := listProd xs hxs
      let wx := (xs.map semigpWord).flatten
      have hwx_eval : ∀ q : Q, A.evalFrom q wx = x.toFun q := evalFrom_listProd_semigpWord xs hxs
      have hwx_len : d + 1 ≤ wx.length := le_trans hxs_len (length_flatten_semigpWord xs)
      have hone : ∀ (p : Q) (u v : PartialDFA.TransitionSemigroup A) (r₁ : Q),
          (x * u * x * v * x).toFun p = some r₁ →
          A.OptReaches ((x * v * x * u * x).toFun p) (some r₁) := by
        intro p u v r₁ hr₁
        obtain ⟨_, h_dup_v, h_dup_uv⟩ := xyx_consequences hxyx hx u v
        have hr₁_v : (v * x).toFun r₁ = some r₁ := by
          have h1 : ((x * u * x * v * x) * (v * x)).toFun p = some r₁ := by
            have heq : (x * u * x * v * x) * (v * x) = x * u * x * v * x := by
              simpa [x, mul_assoc] using h_dup_v.symm
            rw [heq, hr₁]
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hr₁, Option.bind_some] at h1
          exact h1
        have hr₁_uv : (u * x * v * x).toFun r₁ = some r₁ := by
          have h1 : ((x * u * x * v * x) * (u * x * v * x)).toFun p = some r₁ := by
            have heq : (x * u * x * v * x) * (u * x * v * x) = x * u * x * v * x := by
              simpa [x, mul_assoc] using h_dup_uv.symm
            rw [heq, hr₁]
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hr₁, Option.bind_some] at h1
          exact h1
        by_cases hpx_eq : x.toFun p = some r₁
        · have hpxvx : (x * v * x).toFun p = some r₁ := by
            rw [mul_toFun_eq_bind (a := x) (b := v * x) (by simp [mul_assoc]),
              hpx_eq, Option.bind_some, hr₁_v]
          have hstep : ((x * v * x * u * x) * (v * x)).toFun p = some r₁ := by
            rw [mul_toFun_eq_bind (a := x * v * x) (b := u * x * v * x) (by simp [mul_assoc]),
              hpxvx, Option.bind_some, hr₁_uv]
          cases h2 : (x * v * x * u * x).toFun p with
          | none =>
            rw [PartialDFA.TransitionSemigroup.mul_toFun, h2, Option.bind_none] at hstep
            cases hstep
          | some r₂ =>
            rw [PartialDFA.TransitionSemigroup.mul_toFun, h2, Option.bind_some] at hstep
            rw [A.optReaches_some_some]
            exact A.reaches_of_action hstep
        · have hq₀_some : ∃ q₀ : Q, (x * u * x * v).toFun p = some q₀ ∧ x.toFun q₀ = some r₁ := by
            rw [PartialDFA.TransitionSemigroup.mul_toFun] at hr₁
            cases hq₀ : (x * u * x * v).toFun p with
            | none => rw [hq₀, Option.bind_none] at hr₁; cases hr₁
            | some q₀ => rw [hq₀, Option.bind_some] at hr₁; exact ⟨q₀, rfl, hr₁⟩
          obtain ⟨q₀, hq₀, hq₀x⟩ := hq₀_some
          have hp₁_some : ∃ p₁ : Q, x.toFun p = some p₁ ∧ (u * x * v).toFun p₁ = some q₀ := by
            rw [mul_toFun_eq_bind (a := x) (b := u * x * v) (by simp [mul_assoc])] at hq₀
            cases hp₁ : x.toFun p with
            | none => rw [hp₁, Option.bind_none] at hq₀; cases hq₀
            | some p₁ => rw [hp₁, Option.bind_some] at hq₀; exact ⟨p₁, rfl, hq₀⟩
          obtain ⟨p₁, hp₁, hp₁_q₀⟩ := hp₁_some
          have hp₁_ne : p₁ ≠ r₁ := fun h => hpx_eq (by rw [hp₁, h])
          have hvalid : ∀ i ≤ wx.length, ∃ a b : Q,
              A.evalFrom p (wx.take i) = some a ∧
              A.evalFrom q₀ (wx.take i) = some b ∧
              A.StrictlyReaches a b := by
            intro i hi
            obtain ⟨a, ha, ha_drop⟩ := evalFrom_prefix_isSome (by rw [hwx_eval]; exact hp₁) i
            obtain ⟨b, hb, hb_drop⟩ := evalFrom_prefix_isSome (by rw [hwx_eval]; exact hq₀x) i
            refine ⟨a, b, ha, hb, (A.strictlyReaches_iff).mpr ⟨?_, ?_⟩⟩
            · exact A.reaches_trans ((A.reaches_iff).mpr ⟨wx.drop i, ha_drop⟩)
                (A.reaches_trans (A.reaches_of_action hp₁_q₀)
                  ((A.reaches_iff).mpr ⟨wx.take i, hb⟩))
            · intro hab; subst hab
              rw [ha_drop] at hb_drop
              exact hp₁_ne (Option.some.inj hb_drop)
          have hsr0 : A.StrictlyReaches p q₀ := by
            obtain ⟨a, b, ha, hb, hsr⟩ := hvalid 0 (Nat.zero_le _)
            simp only [List.take_zero, PartialDFA.evalFrom_nil, Option.some.injEq] at ha hb
            rwa [ha, hb]
          let Φ : PartialDFA.TwoTuplePath A := ⟨⟨p, q₀, hsr0⟩, wx, hvalid⟩
          have hΦ_len : d + 1 ≤ Φ.length := by rw [Φ.length_eq]; exact hwx_len
          have hex_scc : ∃ i : ℕ, ∃ hi : i ≤ d + 1,
              A.InTwoTupleSCC (Φ.nodeAt i (le_trans hi hΦ_len)) := by
            by_contra hnone
            push Not at hnone
            have hss : (Φ.take (d + 1) hΦ_len).IsStronglySimplePath := by
              rw [PartialDFA.TwoTuplePath.isStronglySimplePath_iff]
              intro i hi
              rw [Φ.take_nodeAt (d + 1) hΦ_len i hi]
              exact hnone i (by simpa using hi)
            exact hno (Φ.take (d + 1) hΦ_len) hss (by simp)
          obtain ⟨i, hi, hscc_i⟩ := hex_scc
          let w₁ := wx.take i
          let w₂ := wx.drop i
          let nd := Φ.nodeAt i (le_trans hi hΦ_len)
          have hnd_fst : A.evalFrom p w₁ = some nd.fst := Φ.nodeAt_fst_eq i (le_trans hi hΦ_len)
          have hnd_snd : A.evalFrom q₀ w₁ = some nd.snd := Φ.nodeAt_snd_eq i (le_trans hi hΦ_len)
          have hnd_fst_drop : A.evalFrom nd.fst w₂ = some p₁ := by
            have h1 : A.evalFrom p (w₁ ++ w₂) = some p₁ := by
              rw [List.take_append_drop, hwx_eval]; exact hp₁
            rw [A.evalFrom_append, hnd_fst, Option.bind_some] at h1; exact h1
          have hnd_snd_drop : A.evalFrom nd.snd w₂ = some r₁ := by
            have h1 : A.evalFrom q₀ (w₁ ++ w₂) = some r₁ := by
              rw [List.take_append_drop, hwx_eval]; exact hq₀x
            rw [A.evalFrom_append, hnd_snd, Option.bind_some] at h1; exact h1
          let wt := w₂ ++ semigpWord (u * x * v) ++ w₁
          have hwt_ne : wt ≠ [] := by
            simp only [wt]
            intro hnil
            have h1 := List.append_eq_nil_iff.mp hnil
            have h2 := List.append_eq_nil_iff.mp h1.1
            exact semigpWord_ne_nil (u * x * v) h2.2
          let st := PartialDFA.TransitionSemigroup.ofWord A (freeWordOfList wt hwt_ne)
          have hst_fst : st.toFun nd.fst = some nd.snd := by
            simp only [st, wt, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
              A.evalFrom_append, hnd_fst_drop, Option.bind_some, evalFrom_semigpWord, hp₁_q₀,
              hnd_snd]
          have hr_nd_t : A.OptReaches (st.toFun nd.snd) (some nd.snd) :=
            (hkmm'.2 hscc_i st).mp (by rw [hst_fst, A.optReaches_some_some]; exact A.reaches_refl _)
          have hr₁_to_nd : A.Reaches r₁ nd.snd := by
            rw [A.optReaches_iff] at hr_nd_t
            obtain ⟨z₀, _, hz₀, hnd_eq, hz₀_nd⟩ := hr_nd_t
            cases hnd_eq
            simp only [st, wt, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
              A.evalFrom_append, hnd_snd_drop, Option.bind_some] at hz₀
            exact A.reaches_trans ((A.reaches_iff).mpr ⟨semigpWord (u * x * v) ++ w₁, by
              rw [A.evalFrom_append]; exact hz₀⟩) hz₀_nd
          let ws := w₂ ++ semigpWord (v * x * u * x)
          have hws_ne : ws ≠ [] := by
            simp only [ws]
            intro hnil
            exact semigpWord_ne_nil _ (List.append_eq_nil_iff.mp hnil).2
          let ss := PartialDFA.TransitionSemigroup.ofWord A (freeWordOfList ws hws_ne)
          have hss_snd : ss.toFun nd.snd = (v * x * u * x).toFun r₁ := by
            simp only [ss, ws, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
              A.evalFrom_append, hnd_snd_drop, Option.bind_some, evalFrom_semigpWord]
          have hss_snd_reach : A.OptReaches (ss.toFun nd.snd) (some nd.snd) := by
            have h1 : ((v * x * u * x) * (v * x)).toFun r₁ = some r₁ := by
              have heq : (v * x * u * x) * (v * x) = (v * x) * (u * x * v * x) := by
                simp [mul_assoc]
              rw [heq, PartialDFA.TransitionSemigroup.mul_toFun, hr₁_v, Option.bind_some, hr₁_uv]
            rw [hss_snd]
            cases h2 : (v * x * u * x).toFun r₁ with
            | none =>
              rw [PartialDFA.TransitionSemigroup.mul_toFun, h2, Option.bind_none] at h1
              cases h1
            | some w =>
              rw [PartialDFA.TransitionSemigroup.mul_toFun, h2, Option.bind_some] at h1
              rw [A.optReaches_some_some]
              exact A.reaches_trans (A.reaches_of_action h1) hr₁_to_nd
          have hss_fst_reach := (hkmm'.2 hscc_i ss).mpr hss_snd_reach
          have hss_fst : ss.toFun nd.fst = (x * v * x * u * x).toFun p := by
            have heq : x * v * x * u * x = x * (v * x * u * x) := by simp [mul_assoc]
            rw [heq, PartialDFA.TransitionSemigroup.mul_toFun, hp₁, Option.bind_some]
            simp only [ss, ws, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList,
              A.evalFrom_append, hnd_fst_drop, Option.bind_some, evalFrom_semigpWord]
          rw [hss_fst, A.optReaches_iff] at hss_fst_reach
          obtain ⟨r₂, _, hr₂, hnd_eq, hr₂_nd⟩ := hss_fst_reach
          cases hnd_eq
          rw [hr₂, A.optReaches_some_some]
          exact A.reaches_trans hr₂_nd ((A.reaches_iff).mpr ⟨w₂, hnd_snd_drop⟩)
      apply PartialDFA.TransitionSemigroup.ext
      funext p
      cases h1 : (x * y * x * z * x).toFun p with
      | none =>
        cases h2 : (x * z * x * y * x).toFun p with
        | none => rfl
        | some r₂ =>
          have hopt := hone p z y r₂ h2
          rw [h1] at hopt
          exact absurd hopt (A.optReaches_none_left _)
      | some r₁ =>
        have hopt1 := hone p y z r₁ h1
        cases h2 : (x * z * x * y * x).toFun p with
        | none =>
          rw [h2] at hopt1
          exact absurd hopt1 (A.optReaches_none_left _)
        | some r₂ =>
          rw [h2, A.optReaches_some_some] at hopt1
          have hopt2 := hone p z y r₂ h2
          rw [h1, A.optReaches_some_some] at hopt2
          have hscc_r : A.SameSCC r₁ r₂ := (A.sameSCC_iff).mpr ⟨hopt2, hopt1⟩
          congr 1
          by_contra hne_r
          obtain ⟨_, h_dup_z, _⟩ := xyx_consequences hxyx hx y z
          obtain ⟨_, h_dup_y, _⟩ := xyx_consequences hxyx hx z y
          have hrzx : (z * x).toFun r₁ = some r₁ := by
            have h3 : ((x * y * x * z * x) * (z * x)).toFun p = some r₁ := by
              have heq : (x * y * x * z * x) * (z * x) = x * y * x * z * x := by
                simpa [x, mul_assoc] using h_dup_z.symm
              rw [heq, h1]
            rw [PartialDFA.TransitionSemigroup.mul_toFun, h1, Option.bind_some] at h3
            exact h3
          have hryx : (y * x).toFun r₂ = some r₂ := by
            have h3 : ((x * z * x * y * x) * (y * x)).toFun p = some r₂ := by
              have heq : (x * z * x * y * x) * (y * x) = x * z * x * y * x := by
                simpa [x, mul_assoc] using h_dup_y.symm
              rw [heq, h2]
            rw [PartialDFA.TransitionSemigroup.mul_toFun, h2, Option.bind_some] at h3
            exact h3
          cases hu₁ : z.toFun r₁ with
          | none => rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₁] at hrzx; cases hrzx
          | some u₁ =>
            rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₁, Option.bind_some] at hrzx
            cases hu₂ : y.toFun r₂ with
            | none => rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₂] at hryx; cases hryx
            | some u₂ =>
              rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₂, Option.bind_some] at hryx
              have hscc_u1 : A.SameSCC u₁ r₁ :=
                (A.sameSCC_iff).mpr ⟨A.reaches_of_action hrzx, A.reaches_of_action hu₁⟩
              have hscc_u2 : A.SameSCC u₂ r₁ :=
                A.sameSCC_trans
                  ((A.sameSCC_iff).mpr ⟨A.reaches_of_action hryx, A.reaches_of_action hu₂⟩)
                  (A.sameSCC_symm hscc_r)
              have hvalid : ∀ i ≤ wx.length, ∃ a b : Q,
                  A.evalFrom u₁ (wx.take i) = some a ∧
                  A.evalFrom u₂ (wx.take i) = some b ∧
                  A.StrictlyReaches a b := by
                intro i hi
                obtain ⟨a, ha, ha_drop⟩ := evalFrom_prefix_isSome (by rw [hwx_eval]; exact hrzx) i
                obtain ⟨b, hb, hb_drop⟩ := evalFrom_prefix_isSome (by rw [hwx_eval]; exact hryx) i
                have ha_scc : A.SameSCC a r₁ := (A.sameSCC_iff).mpr
                  ⟨(A.reaches_iff).mpr ⟨wx.drop i, ha_drop⟩,
                    A.reaches_trans ((A.sameSCC_iff).mp hscc_u1).2
                      ((A.reaches_iff).mpr ⟨wx.take i, ha⟩)⟩
                have hb_scc : A.SameSCC b r₁ := (A.sameSCC_iff).mpr
                  ⟨A.reaches_trans ((A.reaches_iff).mpr ⟨wx.drop i, hb_drop⟩)
                      ((A.sameSCC_iff).mp hscc_r).2,
                    A.reaches_trans ((A.sameSCC_iff).mp hscc_u2).2
                      ((A.reaches_iff).mpr ⟨wx.take i, hb⟩)⟩
                refine ⟨a, b, ha, hb, (A.strictlyReaches_iff).mpr
                  ⟨((A.sameSCC_iff).mp (A.sameSCC_trans ha_scc (A.sameSCC_symm hb_scc))).1, ?_⟩⟩
                intro hab; subst hab
                rw [ha_drop] at hb_drop
                exact hne_r (Option.some.inj hb_drop)
              have hsr0 : A.StrictlyReaches u₁ u₂ := by
                obtain ⟨a, b, ha, hb, hsr⟩ := hvalid 0 (Nat.zero_le _)
                simp only [List.take_zero, PartialDFA.evalFrom_nil, Option.some.injEq] at ha hb
                rwa [ha, hb]
              let Ψ : PartialDFA.TwoTuplePath A := ⟨⟨u₁, u₂, hsr0⟩, wx, hvalid⟩
              have hΨ_len : d + 1 ≤ Ψ.length := by rw [Ψ.length_eq]; exact hwx_len
              have hΨ_ss : (Ψ.take (d + 1) hΨ_len).IsStronglySimplePath := by
                rw [PartialDFA.TwoTuplePath.isStronglySimplePath_iff]
                intro i hi
                rw [Ψ.take_nodeAt (d + 1) hΨ_len i hi]
                have hiΨ : i ≤ Ψ.length := le_trans (by simpa using hi) hΨ_len
                have ha := Ψ.nodeAt_fst_eq i hiΨ
                have hb := Ψ.nodeAt_snd_eq i hiΨ
                have ha_drop : A.Reaches (Ψ.nodeAt i hiΨ).fst r₁ := by
                  obtain ⟨a', ha', ha'_drop⟩ :=
                    evalFrom_prefix_isSome (by rw [hwx_eval]; exact hrzx) i
                  rw [ha] at ha'
                  rw [Option.some.inj ha']; exact (A.reaches_iff).mpr ⟨_, ha'_drop⟩
                have hb_drop : A.Reaches (Ψ.nodeAt i hiΨ).snd r₂ := by
                  obtain ⟨b', hb', hb'_drop⟩ :=
                    evalFrom_prefix_isSome (by rw [hwx_eval]; exact hryx) i
                  rw [hb] at hb'
                  rw [Option.some.inj hb']; exact (A.reaches_iff).mpr ⟨_, hb'_drop⟩
                have ha_scc : A.SameSCC (Ψ.nodeAt i hiΨ).fst r₁ := (A.sameSCC_iff).mpr
                  ⟨ha_drop, A.reaches_trans ((A.sameSCC_iff).mp hscc_u1).2
                    ((A.reaches_iff).mpr ⟨_, ha⟩)⟩
                have hb_scc : A.SameSCC (Ψ.nodeAt i hiΨ).snd r₁ := (A.sameSCC_iff).mpr
                  ⟨A.reaches_trans hb_drop ((A.sameSCC_iff).mp hscc_r).2,
                    A.reaches_trans ((A.sameSCC_iff).mp hscc_u2).2
                      ((A.reaches_iff).mpr ⟨_, hb⟩)⟩
                exact hkmm'.1 (A.sameSCC_trans ha_scc (A.sameSCC_symm hb_scc))
                  (Ψ.nodeAt i hiΨ).reaches
              exact hno (Ψ.take (d + 1) hΨ_len) hΨ_ss (by simp)

/-- **Lemma 3.7 (`main.tex:489-499`)** for a finite locally testable automaton. -/
theorem lemma_3_7 [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsStronglySimplePath → Φ.length ≠ k - 1)
    (hxyx : SatisfiesXYX k (PartialDFA.TransitionSemigroup A)) :
    SatisfiesBeta k (PartialDFA.TransitionSemigroup A) :=
  lemma_3_7_of_satisfiesKMM (satisfiesKMM_of_isLocallyTestable hlt) hk hno hxyx

/-- **Corollary of Lemma 3.7 (`main.tex:558-566`)** under `SatisfiesKMM A`. -/
theorem corollary_3_7_of_satisfiesKMM {A : PartialDFA α Q} (hkmm : SatisfiesKMM A)
    {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≠ k - 1)
    (hxyx : SatisfiesXYX k (PartialDFA.TransitionSemigroup A)) :
    SatisfiesBeta k (PartialDFA.TransitionSemigroup A) :=
  lemma_3_7_of_satisfiesKMM hkmm hk (fun Φ hss => hno Φ hss.isSimple) hxyx

/-- **Corollary of Lemma 3.7 (`main.tex:558-566`)** for a finite locally testable automaton. -/
theorem corollary_3_7 [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≠ k - 1)
    (hxyx : SatisfiesXYX k (PartialDFA.TransitionSemigroup A)) :
    SatisfiesBeta k (PartialDFA.TransitionSemigroup A) :=
  corollary_3_7_of_satisfiesKMM (satisfiesKMM_of_isLocallyTestable hlt) hk hno hxyx

/-- **Lemma 3.8 (`main.tex:568-577`)**: if `ΓΓ` has no `SCC`-restricted path of length `k - 1`
(`k ≥ 1`) and `S(A)` satisfies `xyx = xyxyx`, then `S(A)` satisfies `xyxzx = xyxzxyx` for all
`x ∈ S^{k-1}` and `y, z ∈ S`. -/
theorem lemma_3_8 {A : PartialDFA α Q} {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath → Φ.length ≠ k - 1)
    (hxyx : SatisfiesXYX k (PartialDFA.TransitionSemigroup A))
    {x : PartialDFA.TransitionSemigroup A} (hx : InSemigroupPower _ (k - 1) x)
    (y z : PartialDFA.TransitionSemigroup A) :
    x * y * x * z * x = x * y * x * z * x * y * x := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      have hidem : ∀ s : PartialDFA.TransitionSemigroup A, s = s * s :=
        satisfiesXYX_one_iff.mp hxyx
      have hdup : (x * y * x * z * x * y * x) * (z * x) = x * y * x * z * x := by
        calc
          (x * y * x * z * x * y * x) * (z * x)
              = x * ((y * x * z * x) * (y * x * z * x)) := by simp [mul_assoc]
          _ = x * (y * x * z * x) := by rw [← hidem (y * x * z * x)]
          _ = x * y * x * z * x := by simp [mul_assoc]
      apply PartialDFA.TransitionSemigroup.ext
      funext p
      cases h1 : (x * y * x * z * x).toFun p with
      | none =>
        rw [mul_toFun_eq_bind (a := x * y * x * z * x) (b := y * x) (by simp [mul_assoc]),
          h1, Option.bind_none]
      | some r₁ =>
        have h2 : ((x * y * x * z * x * y * x) * (z * x)).toFun p = some r₁ := by
          rw [hdup, h1]
        cases h3 : (x * y * x * z * x * y * x).toFun p with
        | none =>
          rw [PartialDFA.TransitionSemigroup.mul_toFun, h3, Option.bind_none] at h2
          cases h2
        | some r₂ =>
          rw [PartialDFA.TransitionSemigroup.mul_toFun, h3, Option.bind_some] at h2
          have h12 : (y * x).toFun r₁ = some r₂ := by
            rw [mul_toFun_eq_bind (a := x * y * x * z * x) (b := y * x) (by simp [mul_assoc]),
              h1, Option.bind_some] at h3
            exact h3
          congr 1
          by_contra hne
          have hsr : A.StrictlyReaches r₁ r₂ :=
            (A.strictlyReaches_iff).mpr ⟨A.reaches_of_action h12, hne⟩
          let Φ : PartialDFA.TwoTuplePath A := ⟨⟨r₁, r₂, hsr⟩, [], fun i hi => by
            have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
            subst hi0; exact ⟨r₁, r₂, by simp, by simp, hsr⟩⟩
          have hΦ0 : Φ.length = 0 := by rw [Φ.length_eq]; rfl
          have hres : Φ.IsSCCRestrictedPath := by
            rw [PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff]
            intro i hi
            have hi0 : i = 0 := by omega
            subst hi0; rw [Φ.nodeAt_zero]
            exact ⟨A.sameSCC_refl r₁,
              (A.sameSCC_iff).mpr ⟨A.reaches_of_action h12, A.reaches_of_action h2⟩⟩
          exact hno Φ hres hΦ0
    | succ d =>
      rcases inSemigroupPower_iff.mp hx with ⟨xs, hxs, hxs_len, rfl⟩
      let x := listProd xs hxs
      let wx := (xs.map semigpWord).flatten
      have hwx_eval : ∀ q : Q, A.evalFrom q wx = x.toFun q := evalFrom_listProd_semigpWord xs hxs
      have hwx_len : d + 1 ≤ wx.length := le_trans hxs_len (length_flatten_semigpWord xs)
      obtain ⟨_, h_dup_z, h_dup_yz⟩ := xyx_consequences hxyx hx y z
      have h_dup_y : x * y * x * z * x * y * x = x * y * x * z * x * y * x * y * x := by
        have h1 := satisfiesXYX_add_two_iff.mp hxyx x hx y
        calc
          x * y * x * z * x * y * x = (x * y * x * z) * (x * y * x) := by simp [mul_assoc]
          _ = (x * y * x * z) * (x * y * x * y * x) := congrArg (fun t => (x * y * x * z) * t) h1
          _ = x * y * x * z * x * y * x * y * x := by simp [mul_assoc]
      apply PartialDFA.TransitionSemigroup.ext
      funext p
      cases h1 : (x * y * x * z * x).toFun p with
      | none =>
        have heq : x * y * x * z * x * y * x = (x * y * x * z * x) * (y * x) := by simp [mul_assoc]
        rw [heq, PartialDFA.TransitionSemigroup.mul_toFun, h1, Option.bind_none]
      | some r₁ =>
        have h2 : ((x * y * x * z * x * y * x) * (z * x)).toFun p = some r₁ := by
          have h3 : (x * y * x * z * x * y * x) * (z * x) = x * y * x * z * x := by
            simpa [x, mul_assoc] using h_dup_yz.symm
          rw [h3, h1]
        cases h3 : (x * y * x * z * x * y * x).toFun p with
        | none =>
          rw [PartialDFA.TransitionSemigroup.mul_toFun, h3, Option.bind_none] at h2
          cases h2
        | some r₂ =>
          rw [PartialDFA.TransitionSemigroup.mul_toFun, h3, Option.bind_some] at h2
          have h12 : (y * x).toFun r₁ = some r₂ := by
            have heq : x * y * x * z * x * y * x = (x * y * x * z * x) * (y * x) := by
              simp [mul_assoc]
            rw [heq, PartialDFA.TransitionSemigroup.mul_toFun, h1, Option.bind_some] at h3
            exact h3
          have hscc_r : A.SameSCC r₁ r₂ :=
            (A.sameSCC_iff).mpr ⟨A.reaches_of_action h12, A.reaches_of_action h2⟩
          congr 1
          by_contra hne_r
          have hrzx : (z * x).toFun r₁ = some r₁ := by
            have h4 : ((x * y * x * z * x) * (z * x)).toFun p = some r₁ := by
              have heq : (x * y * x * z * x) * (z * x) = x * y * x * z * x := by
                simpa [x, mul_assoc] using h_dup_z.symm
              rw [heq, h1]
            rw [PartialDFA.TransitionSemigroup.mul_toFun, h1, Option.bind_some] at h4
            exact h4
          have hryx : (y * x).toFun r₂ = some r₂ := by
            have h4 : ((x * y * x * z * x * y * x) * (y * x)).toFun p = some r₂ := by
              have heq : (x * y * x * z * x * y * x) * (y * x) = x * y * x * z * x * y * x := by
                simpa [x, mul_assoc] using h_dup_y.symm
              rw [heq, h3]
            rw [PartialDFA.TransitionSemigroup.mul_toFun, h3, Option.bind_some] at h4
            exact h4
          cases hu₁ : z.toFun r₁ with
          | none => rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₁] at hrzx; cases hrzx
          | some u₁ =>
            rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₁, Option.bind_some] at hrzx
            cases hu₂ : y.toFun r₂ with
            | none => rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₂] at hryx; cases hryx
            | some u₂ =>
              rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₂, Option.bind_some] at hryx
              have hscc_u1 : A.SameSCC u₁ r₁ :=
                (A.sameSCC_iff).mpr ⟨A.reaches_of_action hrzx, A.reaches_of_action hu₁⟩
              have hscc_u2 : A.SameSCC u₂ r₁ :=
                A.sameSCC_trans
                  ((A.sameSCC_iff).mpr ⟨A.reaches_of_action hryx, A.reaches_of_action hu₂⟩)
                  (A.sameSCC_symm hscc_r)
              have hvalid : ∀ i ≤ wx.length, ∃ a b : Q,
                  A.evalFrom u₁ (wx.take i) = some a ∧
                  A.evalFrom u₂ (wx.take i) = some b ∧
                  A.StrictlyReaches a b := by
                intro i hi
                obtain ⟨a, ha, ha_drop⟩ := evalFrom_prefix_isSome (by rw [hwx_eval]; exact hrzx) i
                obtain ⟨b, hb, hb_drop⟩ := evalFrom_prefix_isSome (by rw [hwx_eval]; exact hryx) i
                have ha_scc : A.SameSCC a r₁ := (A.sameSCC_iff).mpr
                  ⟨(A.reaches_iff).mpr ⟨wx.drop i, ha_drop⟩,
                    A.reaches_trans ((A.sameSCC_iff).mp hscc_u1).2
                      ((A.reaches_iff).mpr ⟨wx.take i, ha⟩)⟩
                have hb_scc : A.SameSCC b r₁ := (A.sameSCC_iff).mpr
                  ⟨A.reaches_trans ((A.reaches_iff).mpr ⟨wx.drop i, hb_drop⟩)
                      ((A.sameSCC_iff).mp hscc_r).2,
                    A.reaches_trans ((A.sameSCC_iff).mp hscc_u2).2
                      ((A.reaches_iff).mpr ⟨wx.take i, hb⟩)⟩
                refine ⟨a, b, ha, hb, (A.strictlyReaches_iff).mpr
                  ⟨((A.sameSCC_iff).mp (A.sameSCC_trans ha_scc (A.sameSCC_symm hb_scc))).1, ?_⟩⟩
                intro hab; subst hab
                rw [ha_drop] at hb_drop
                exact hne_r (Option.some.inj hb_drop)
              have hsr0 : A.StrictlyReaches u₁ u₂ := by
                obtain ⟨a, b, ha, hb, hsr⟩ := hvalid 0 (Nat.zero_le _)
                simp only [List.take_zero, PartialDFA.evalFrom_nil, Option.some.injEq] at ha hb
                rwa [ha, hb]
              let Ψ : PartialDFA.TwoTuplePath A := ⟨⟨u₁, u₂, hsr0⟩, wx, hvalid⟩
              have hΨ_len : d + 1 ≤ Ψ.length := by rw [Ψ.length_eq]; exact hwx_len
              have hΨ_res : (Ψ.take (d + 1) hΨ_len).IsSCCRestrictedPath := by
                rw [PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff]
                intro i hi
                rw [Ψ.take_nodeAt (d + 1) hΨ_len i hi]
                have hiΨ : i ≤ Ψ.length := le_trans (by simpa using hi) hΨ_len
                have ha := Ψ.nodeAt_fst_eq i hiΨ
                have hb := Ψ.nodeAt_snd_eq i hiΨ
                have ha_drop : A.Reaches (Ψ.nodeAt i hiΨ).fst r₁ := by
                  obtain ⟨a', ha', ha'_drop⟩ :=
                    evalFrom_prefix_isSome (by rw [hwx_eval]; exact hrzx) i
                  rw [ha] at ha'
                  rw [Option.some.inj ha']; exact (A.reaches_iff).mpr ⟨_, ha'_drop⟩
                have hb_drop : A.Reaches (Ψ.nodeAt i hiΨ).snd r₂ := by
                  obtain ⟨b', hb', hb'_drop⟩ :=
                    evalFrom_prefix_isSome (by rw [hwx_eval]; exact hryx) i
                  rw [hb] at hb'
                  rw [Option.some.inj hb']; exact (A.reaches_iff).mpr ⟨_, hb'_drop⟩
                have ha_scc : A.SameSCC (Ψ.nodeAt i hiΨ).fst r₁ := (A.sameSCC_iff).mpr
                  ⟨ha_drop, A.reaches_trans ((A.sameSCC_iff).mp hscc_u1).2
                    ((A.reaches_iff).mpr ⟨_, ha⟩)⟩
                have hb_scc : A.SameSCC (Ψ.nodeAt i hiΨ).snd r₁ := (A.sameSCC_iff).mpr
                  ⟨A.reaches_trans hb_drop ((A.sameSCC_iff).mp hscc_r).2,
                    A.reaches_trans ((A.sameSCC_iff).mp hscc_u2).2
                      ((A.reaches_iff).mpr ⟨_, hb⟩)⟩
                rw [Ψ.take_start]
                exact ⟨A.sameSCC_trans hscc_u1 (A.sameSCC_symm ha_scc),
                  A.sameSCC_trans hscc_u1 (A.sameSCC_symm hb_scc)⟩
              exact hno (Ψ.take (d + 1) hΨ_len) hΨ_res (by simp)

/-! ## Theorem 3.9, Lemma 5.1, KMM Sufficiency, Theorems 3.10, 3.11, and 5.2 -/

/-- **Theorem 3.9 (`main.tex:599-608`)** under `SatisfiesKMM A`: if `ΓΓ` contains no simple path
of length `k - 1` (`k ≥ 1`), then both `TransitionSemigroup A` and `A` are `k`-testable. -/
theorem theorem_3_9_of_satisfiesKMM {A : PartialDFA α Q} (hkmm : SatisfiesKMM A)
    {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≠ k - 1) :
    IsKTestableSemigroup k (PartialDFA.TransitionSemigroup A) ∧
      PartialDFA.IsKTestableAutomaton k A := by
  have hα : SatisfiesAlphaAll k (PartialDFA.TransitionSemigroup A) :=
    satisfiesAlphaAll_iff.mpr fun r hr _ => lemma_3_2_alpha_of_satisfiesKMM hkmm hno hr
  have hxyx : SatisfiesXYX k (PartialDFA.TransitionSemigroup A) :=
    satisfiesXYX_of_satisfiesAlpha hk (satisfiesAlphaAll_iff.mp hα k hk le_rfl)
  have hβ : SatisfiesBeta k (PartialDFA.TransitionSemigroup A) :=
    corollary_3_7_of_satisfiesKMM hkmm hk hno hxyx
  exact ⟨isKTestableSemigroup_iff_identities.mpr ⟨hk, hα, hβ⟩,
    isKTestableAutomaton_of_identities hk hα hβ⟩

/-- **Theorem 3.9 (`main.tex:599-608`)** stated for a finite locally testable automaton. -/
theorem theorem_3_9 [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≠ k - 1) :
    IsKTestableSemigroup k (PartialDFA.TransitionSemigroup A) ∧
      PartialDFA.IsKTestableAutomaton k A :=
  theorem_3_9_of_satisfiesKMM (satisfiesKMM_of_isLocallyTestable hlt) hk hno

/-- Arithmetic identity `n * (n - 1) / 2 = (n ^ 2 - n) / 2` for all `n : ℕ`. -/
theorem mul_pred_div_two_eq (n : ℕ) : n * (n - 1) / 2 = (n ^ 2 - n) / 2 := by
  have h : n * (n - 1) = n ^ 2 - n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, sq]
  rw [h]

/-- **Lemma 5.1 (`main.tex:788-794`)** under `SatisfiesKMM A`: for an `n`-state automaton
satisfying KMM, every simple path on `ΓΓ` visits at most `(n^2 - n) / 2` nodes (so its length is
at most `(n^2 - n) / 2 - 1`). -/
theorem lemma_5_1_of_satisfiesKMM [Fintype Q] {A : PartialDFA α Q} (hkmm : SatisfiesKMM A)
    (Φ : PartialDFA.TwoTuplePath A) (hsimp : Φ.IsSimplePath) :
    Φ.length + 1 ≤ (Fintype.card Q ^ 2 - Fintype.card Q) / 2 := by
  classical
  have hkmm' := satisfiesKMM_iff.mp hkmm
  let toPair : Fin (Φ.length + 1) →
      { s : Finset Q // s ∈ Finset.powersetCard 2 (Finset.univ : Finset Q) } := fun i =>
    let v := Φ.nodeAt i.val (Nat.lt_succ_iff.mp i.isLt)
    ⟨{v.fst, v.snd}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_pair ((A.strictlyReaches_iff).mp v.reaches).2⟩⟩
  have hinj : Function.Injective toPair := by
    intro i j hij
    by_contra hne_ij
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne_ij) (by omega)
    have hset : ({(Φ.nodeAt i.val (Nat.lt_succ_iff.mp i.isLt)).fst,
        (Φ.nodeAt i.val (Nat.lt_succ_iff.mp i.isLt)).snd} : Finset Q) =
      {(Φ.nodeAt j.val (Nat.lt_succ_iff.mp j.isLt)).fst,
        (Φ.nodeAt j.val (Nat.lt_succ_iff.mp j.isLt)).snd} := congrArg Subtype.val hij
    let vi := Φ.nodeAt i.val (Nat.lt_succ_iff.mp i.isLt)
    let vj := Φ.nodeAt j.val (Nat.lt_succ_iff.mp j.isLt)
    have hne_v : vi ≠ vj := fun h =>
      hne_ij (Fin.ext ((PartialDFA.TwoTuplePath.isSimplePath_iff).mp hsimp _ _ _ _ h))
    have hmem1 : vi.fst ∈ ({vj.fst, vj.snd} : Finset Q) := by rw [← hset]; simp [vi]
    have hmem2 : vi.snd ∈ ({vj.fst, vj.snd} : Finset Q) := by rw [← hset]; simp [vi]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hswap : vj.fst = vi.snd ∧ vj.snd = vi.fst := by
      have hne_i : vi.fst ≠ vi.snd := ((A.strictlyReaches_iff).mp vi.reaches).2
      have hne_j : vj.fst ≠ vj.snd := ((A.strictlyReaches_iff).mp vj.reaches).2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_i
      · exact absurd (PartialDFA.TwoTupleNode.ext h1 h2) hne_v
      · exact ⟨h2.symm, h1.symm⟩
      · exact absurd (h1.trans h2.symm) hne_i
    have hslice := Φ.evalFrom_nodeAt_slice (Nat.le_of_lt hlt) (Nat.lt_succ_iff.mp j.isLt)
    let w := (Φ.word.take j.val).drop i.val
    have hw_ne : w ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      have hΦw : Φ.word.length = Φ.length := Φ.length_eq.symm
      simp only [w, List.length_drop, List.length_take, List.length_nil] at hlen
      omega
    let s := PartialDFA.TransitionSemigroup.ofWord A (freeWordOfList w hw_ne)
    have hs1 : s.toFun vi.fst = some vi.snd := by
      simp only [s, w, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList]
      rw [hslice.1, hswap.1]
    have hs2 : s.toFun vi.snd = some vi.fst := by
      simp only [s, w, PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList]
      rw [hslice.2, hswap.2]
    have hscc : A.SameSCC vi.fst vi.snd :=
      (A.sameSCC_iff).mpr ⟨A.reaches_of_action hs1, A.reaches_of_action hs2⟩
    have hin : A.InTwoTupleSCC vi :=
      (A.inTwoTupleSCC_iff).mpr ⟨s * s,
        (A.hasRightUnit_iff).mpr (by simp [hs1, hs2]),
        (A.hasRightUnit_iff).mpr (by simp [hs1, hs2])⟩
    exact hkmm'.1 hscc vi.reaches hin
  have hcard := Fintype.card_le_of_injective toPair hinj
  simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Nat.choose_two_right, mul_pred_div_two_eq] at hcard
  exact hcard

/-- **Lemma 5.1 (`main.tex:788-794`)** for a finite locally testable automaton. -/
theorem lemma_5_1 [Fintype Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    (Φ : PartialDFA.TwoTuplePath A) (hsimp : Φ.IsSimplePath) :
    Φ.length + 1 ≤ (Fintype.card Q ^ 2 - Fintype.card Q) / 2 :=
  lemma_5_1_of_satisfiesKMM (satisfiesKMM_of_isLocallyTestable hlt) Φ hsimp

/-- Length-subtraction form of **Lemma 5.1 (`main.tex:788-794`)**. -/
theorem lemma_5_1_le [Fintype Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    (Φ : PartialDFA.TwoTuplePath A) (hsimp : Φ.IsSimplePath) :
    Φ.length ≤ (Fintype.card Q ^ 2 - Fintype.card Q) / 2 - 1 := by
  have := lemma_5_1 hlt Φ hsimp
  omega

/-- **KMM Sufficiency Converse (`[K89]`, `[K91]`)**: every finite partial DFA satisfying the two
KMM conditions (Lemmas 3.1 and 3.1a) has a locally testable transition semigroup and accepts a
locally testable language. -/
theorem isLocallyTestable_of_satisfiesKMM [Finite Q] {A : PartialDFA α Q}
    (hkmm : SatisfiesKMM A) :
    IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A) ∧
    A.IsLocallyTestableAutomaton := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let k := (Fintype.card Q ^ 2 - Fintype.card Q) / 2 + 1
  have hno : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≠ k - 1 := by
    intro Φ hsimp hlen
    have hle := lemma_5_1_of_satisfiesKMM hkmm Φ hsimp
    omega
  obtain ⟨hS, hA⟩ := theorem_3_9_of_satisfiesKMM hkmm (by omega : 1 ≤ k) hno
  exact ⟨isLocallyTestableSemigroup_iff.mpr ⟨k, hS⟩,
    A.isLocallyTestableAutomaton_iff.mpr ⟨k, hA⟩⟩

/-- **Strongly Connected Local Testability Criterion (`[K89]`, `[K91]`, Section 6/7)**: a finite
strongly connected partial DFA is locally testable iff its 2-tuple graph `ΓΓ` has no nontrivial
`SCC` (i.e. `ΓΓ` is acyclic). -/
theorem isLocallyTestable_iff_twoTuple_acyclic_of_stronglyConnected [Finite Q]
    {A : PartialDFA α Q} (hsc : A.IsStronglyConnected) :
    IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A) ↔
      ∀ v : PartialDFA.TwoTupleNode A, ¬ A.InTwoTupleSCC v := by
  constructor
  · intro hlt v
    have hsame : A.SameSCC v.fst v.snd :=
      (A.sameSCC_iff).mpr ⟨(A.isStronglyConnected_iff).mp hsc v.fst v.snd,
        (A.isStronglyConnected_iff).mp hsc v.snd v.fst⟩
    exact lemma_3_1 hlt hsame v.reaches
  · intro hacyc
    have hkmm : SatisfiesKMM A :=
      satisfiesKMM_iff.mpr ⟨fun _ hsr => hacyc ⟨_, _, hsr⟩,
        fun hv => absurd hv (hacyc _)⟩
    exact (isLocallyTestable_of_satisfiesKMM hkmm).1

/-- **Theorem 3.10 (`main.tex:619-632`)**: if `ΓΓ` of a locally testable reduced finite DFA `A`
contains an `SCC`-restricted or `SCC`-semirestricted path of length `k - 2` (`k ≥ 2`), then
identity `β` of `(k - 1)`-testability fails and neither `S(A)` nor `A` is `(k - 1)`-testable;
if moreover all simple paths on `ΓΓ` have length at most `k - 2`, then `A` is precisely
`k`-testable. -/
theorem theorem_3_10 {α : Type u} {Q : Type u} [Finite Q] {A : PartialDFA α Q}
    (hred : A.IsReduced) (hlt : A.IsLocallyTestableAutomaton)
    {k : ℕ} (hk : 2 ≤ k)
    (hex : ∃ Φ : PartialDFA.TwoTuplePath A,
      (Φ.IsSCCRestrictedPath ∨ Φ.IsSCCSemirestrictedPath) ∧ Φ.length = k - 2) :
    (¬ SatisfiesBeta (k - 1) (PartialDFA.TransitionSemigroup A) ∧
      ¬ IsKTestableSemigroup (k - 1) (PartialDFA.TransitionSemigroup A) ∧
      ¬ PartialDFA.IsKTestableAutomaton (k - 1) A) ∧
    ((∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≤ k - 2) →
      PartialDFA.IsPreciselyKTestable k A) := by
  have hltS := (isLocallyTestableAutomaton_iff_semigroup hred).mp hlt
  have hnotβ : ¬ SatisfiesBeta (k - 1) (PartialDFA.TransitionSemigroup A) := by
    rcases hex with ⟨Φ, hres | hsemi, hlen⟩
    · exact lemma_3_4 hltS (by omega) Φ hres (by omega)
    · exact lemma_3_6 (by omega) Φ hsemi (by omega)
  have hnotS : ¬ IsKTestableSemigroup (k - 1) (PartialDFA.TransitionSemigroup A) :=
    fun h => hnotβ (satisfiesBeta_of_isKTestableSemigroup h)
  have hnotA : ¬ PartialDFA.IsKTestableAutomaton (k - 1) A :=
    fun h => hnotS (PartialDFA.isKTestableSemigroup_of_isKTestableAutomaton hred h)
  refine ⟨⟨hnotβ, hnotS, hnotA⟩, fun hmax => ?_⟩
  rw [PartialDFA.isPreciselyKTestable_iff_of_ge_two hk]
  refine ⟨(theorem_3_9 hltS (by omega) fun Φ hsimp hlen => by
    have := hmax Φ hsimp; omega).2, hnotA⟩

/-- **Theorem 3.11 (`main.tex:634-642`)**: if `Γ` of a locally testable reduced finite DFA `A` is
strongly connected and the maximum length of simple (equivalently strongly simple) paths on `ΓΓ`
is `k - 2` (`k ≥ 2`), then `A` is precisely `k`-testable. -/
theorem theorem_3_11 {α : Type u} {Q : Type u} [Finite Q] {A : PartialDFA α Q}
    (hred : A.IsReduced) (hlt : A.IsLocallyTestableAutomaton) (hsc : A.IsStronglyConnected)
    {k : ℕ} (hk : 2 ≤ k)
    (hex : ∃ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath ∧ Φ.length = k - 2)
    (hmax : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSimplePath → Φ.length ≤ k - 2) :
    PartialDFA.IsPreciselyKTestable k A := by
  have hex_res : ∃ Φ : PartialDFA.TwoTuplePath A,
      (Φ.IsSCCRestrictedPath ∨ Φ.IsSCCSemirestrictedPath) ∧ Φ.length = k - 2 := by
    rcases hex with ⟨Φ, _, hlen⟩
    refine ⟨Φ, Or.inl ?_, hlen⟩
    rw [PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff]
    intro i hi
    exact ⟨(A.sameSCC_iff).mpr ⟨(A.isStronglyConnected_iff).mp hsc _ _,
        (A.isStronglyConnected_iff).mp hsc _ _⟩,
      (A.sameSCC_iff).mpr ⟨(A.isStronglyConnected_iff).mp hsc _ _,
        (A.isStronglyConnected_iff).mp hsc _ _⟩⟩
  exact (theorem_3_10 hred hlt hk hex_res).2 hmax

/-- **Theorem 5.2 (`main.tex:812-817`)**: if `A` is a locally testable deterministic finite
automaton with `n` states, then both `TransitionSemigroup A` and `A` are
`((n^2 - n) / 2 + 1)`-testable. -/
theorem theorem_5_2 [Fintype Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A)) :
    IsKTestableSemigroup ((Fintype.card Q ^ 2 - Fintype.card Q) / 2 + 1)
        (PartialDFA.TransitionSemigroup A) ∧
      PartialDFA.IsKTestableAutomaton ((Fintype.card Q ^ 2 - Fintype.card Q) / 2 + 1) A := by
  refine theorem_3_9 hlt (Nat.le_add_left 1 _) fun Φ hsimp hlen => ?_
  have hle := lemma_5_1 hlt Φ hsimp
  omega

/-- Reduced-automaton version of **Theorem 5.2 (`main.tex:812-817`)**. -/
theorem theorem_5_2_automaton {α : Type u} {Q : Type u} [Fintype Q] {A : PartialDFA α Q}
    (hred : A.IsReduced) (hlt : A.IsLocallyTestableAutomaton) :
    IsKTestableSemigroup ((Fintype.card Q ^ 2 - Fintype.card Q) / 2 + 1)
        (PartialDFA.TransitionSemigroup A) ∧
      PartialDFA.IsKTestableAutomaton ((Fintype.card Q ^ 2 - Fintype.card Q) / 2 + 1) A :=
  theorem_5_2 ((isLocallyTestableAutomaton_iff_semigroup hred).mp hlt)

end Papers.arxiv_2011_06253
