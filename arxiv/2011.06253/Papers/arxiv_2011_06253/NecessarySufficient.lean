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

public import Papers.arxiv_2011_06253.BetaBounds

/-!
# Necessary and Sufficient Conditions for Complete DFAs (Section 4)

This module formalizes Section 4 of A. N. Trahtman, *"Precise estimation on the order of local
testability of deterministic finite automaton"* (`arXiv:2011.06253`, LNCS 1436, 1998), under the
section's standing completeness hypothesis (`A.IsComplete`, `main.tex:667-672`):

* `lemma_4_1` (**Lemma 4.1**, `main.tex:674-685`): absence of `SCC`-restricted and
  `SCC`-semirestricted paths of length `≥ k - 1`, together with `xyx = xyxyx`, implies `β`.
* `lemma_4_2` and `lemma_4_2_max` (**Lemma 4.2**, `main.tex:738-748`): upper bound on `r`-periodic,
  `SCC`-restricted, and `SCC`-semirestricted path lengths yields `n`-testability.
* `theorem_4_3` and `theorem_4_3_exact` (**Theorem 4.3**, `main.tex:774-784`): exact necessary and
  sufficient characterization `n = max(k, l, m) + 2` for complete reduced locally testable DFAs.
-/

public section

universe u v

namespace Papers.arxiv_2011_06253

variable {α : Type u} {Q : Type v}

/-! ## Completeness Helpers -/

/-- For a complete partial DFA, extract the deterministic next state after reading a word `w`. -/
private noncomputable def completeEval {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (q : Q) (w : List α) : Q :=
  Option.get (A.evalFrom q w) (A.evalFrom_isSome_of_isComplete hcomp q w)

private theorem evalFrom_eq_some_completeEval {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (q : Q) (w : List α) : A.evalFrom q w = some (completeEval hcomp q w) := by
  simp [completeEval]

private theorem completeEval_nil {A : PartialDFA α Q} (hcomp : A.IsComplete) (q : Q) :
    completeEval hcomp q [] = q := by
  apply Option.some.inj
  rw [← evalFrom_eq_some_completeEval, PartialDFA.evalFrom_nil]

private theorem completeEval_append {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (q : Q) (u v : List α) :
    completeEval hcomp q (u ++ v) = completeEval hcomp (completeEval hcomp q u) v := by
  apply Option.some.inj
  rw [← evalFrom_eq_some_completeEval, A.evalFrom_append, evalFrom_eq_some_completeEval,
    Option.bind_some, evalFrom_eq_some_completeEval]

private theorem evalFrom_completeEval_drop {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (q : Q) (w : List α) (i : ℕ) :
    A.evalFrom (completeEval hcomp q (w.take i)) (w.drop i) =
      some (completeEval hcomp q w) := by
  rw [evalFrom_eq_some_completeEval hcomp, ← completeEval_append, List.take_append_drop]

private theorem completeEval_take_succ {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (q : Q) (w : List α) (j : ℕ) (hj : j < w.length) :
    A.step (completeEval hcomp q (w.take j)) (w[j]'hj) =
      some (completeEval hcomp q (w.take (j + 1))) := by
  have htake : w.take (j + 1) = w.take j ++ [w[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  have h1 := evalFrom_eq_some_completeEval hcomp q (w.take (j + 1))
  conv_lhs at h1 => rw [htake]
  rw [A.evalFrom_append, evalFrom_eq_some_completeEval hcomp, Option.bind_some,
    A.evalFrom_singleton] at h1
  exact h1

/-- Find the first step `j` (`L ≤ j < w.length`) where `Reaches (p_j) (q_j)` breaks, given that it
holds at `L` and fails at `w.length`. -/
private theorem exists_first_break {P : ℕ → Prop}
    {L M : ℕ} (hLM : L ≤ M) (hL : P L) (hM : ¬ P M) :
    ∃ j, L ≤ j ∧ j < M ∧ (∀ i, L ≤ i → i ≤ j → P i) ∧ ¬ P (j + 1) := by
  classical
  have hne : L < M := lt_of_le_of_ne hLM (fun h => hM (h ▸ hL))
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hPM : ∀ i, L ≤ i → i ≤ M → P i
    · exact ⟨M, by omega, Nat.lt_succ_self M, hPM, hM⟩
    · push Not at hPM
      obtain ⟨k, hLk, hkM, hnotk⟩ := hPM
      -- Recurse down from `k` via strong induction on `k`.
      clear ih hM hLM hne
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        by_cases hall : ∀ i, L ≤ i → i < k → P i
        · have hkpos : L < k := lt_of_le_of_ne hLk (fun h => hnotk (h ▸ hL))
          refine ⟨k - 1, by omega, by omega, fun i hi1 hi2 => hall i hi1 (by omega), ?_⟩
          rwa [Nat.sub_add_cancel (by omega)]
        · push Not at hall
          obtain ⟨k', hLk', hk'k, hnotk'⟩ := hall
          exact ihk k' hk'k hLk' (by omega) hnotk'

/-! ## Lemma 4.1 -/

/-- **Lemma 4.1 (`main.tex:674-685`)** under `SatisfiesKMM A`: for a complete automaton whose
2-tuple graph `ΓΓ` contains no `SCC`-restricted or `SCC`-semirestricted path of length `≥ k - 1`
(`k ≥ 1`), `SatisfiesXYX k (TransitionSemigroup A)` implies `SatisfiesBeta k`. -/
theorem lemma_4_1_of_satisfiesKMM {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (hkmm : SatisfiesKMM A) {k : ℕ} (hk : 1 ≤ k)
    (hno_res : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath → Φ.length < k - 1)
    (hno_semi : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCSemirestrictedPath → Φ.length < k - 1)
    (hxyx : SatisfiesXYX k (PartialDFA.TransitionSemigroup A)) :
    SatisfiesBeta k (PartialDFA.TransitionSemigroup A) := by
  classical
  have hkmm' := satisfiesKMM_iff.mp hkmm
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      -- `k = 1`: no `SCC`-restricted and no `SCC`-semirestricted paths of length `≥ 0`.
      have hidem : ∀ s : PartialDFA.TransitionSemigroup A, s = s * s :=
        satisfiesXYX_one_iff.mp hxyx
      rw [satisfiesBeta_iff]
      intro xs hlen y z
      cases xs with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [betaTerm_nil]
        -- Show `(y * z).toFun p` reaches `(z * y).toFun p` and vice versa for all `p`.
        have hone : ∀ (p : Q) (u v : PartialDFA.TransitionSemigroup A),
            A.Reaches (completeEval hcomp p (semigpWord (v * u)))
              (completeEval hcomp p (semigpWord (u * v))) := by
          intro p u v
          let q₀ := completeEval hcomp p (semigpWord (u * v))
          let w := semigpWord (v * u)
          have hq₀_eq : (u * v).toFun p = some q₀ := by
            rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
          have hvu_uv : (v * u * (u * v)).toFun q₀ = some q₀ := by
            have hprod : (u * v) * (v * u * (u * v)) = u * v := by
              calc
                (u * v) * (v * u * (u * v)) = u * (v * v) * (u * u) * v := by simp [mul_assoc]
                _ = u * v * u * v := by rw [← hidem v, ← hidem u]
                _ = (u * v) * (u * v) := by simp [mul_assoc]
                _ = u * v := (hidem (u * v)).symm
            have h1 := congrArg (fun s => s.toFun p) hprod
            rw [PartialDFA.TransitionSemigroup.mul_toFun, hq₀_eq, Option.bind_some] at h1
            exact h1
          by_contra hnot
          have hnot_end : ¬ A.Reaches (completeEval hcomp p (w.take w.length))
              (completeEval hcomp q₀ (w.take w.length)) := by
            rw [List.take_length]
            intro hreach
            apply hnot
            have hq_back : A.Reaches (completeEval hcomp q₀ w) q₀ := by
              have h1 : A.evalFrom q₀ w = (v * u).toFun q₀ := evalFrom_semigpWord (v * u) q₀
              rw [evalFrom_eq_some_completeEval hcomp] at h1
              rw [PartialDFA.TransitionSemigroup.mul_toFun, ← h1, Option.bind_some] at hvu_uv
              exact A.reaches_of_action hvu_uv
            exact A.reaches_trans hreach hq_back
          have hstart_reach : A.Reaches (completeEval hcomp p (w.take 0))
              (completeEval hcomp q₀ (w.take 0)) := by
            rw [List.take_zero, completeEval_nil, completeEval_nil]
            exact A.reaches_of_action hq₀_eq
          obtain ⟨j, _, hjlt, hall, hnot_next⟩ :=
            exists_first_break (P := fun i =>
              A.Reaches (completeEval hcomp p (w.take i)) (completeEval hcomp q₀ (w.take i)))
              (Nat.zero_le w.length) hstart_reach hnot_end
          have hreach_j := hall j (Nat.zero_le j) le_rfl
          have hne_j : completeEval hcomp p (w.take j) ≠ completeEval hcomp q₀ (w.take j) := by
            intro heq
            apply hnot_next
            have hs1 := completeEval_take_succ hcomp p w j hjlt
            have hs2 := completeEval_take_succ hcomp q₀ w j hjlt
            rw [heq, hs2] at hs1
            rw [Option.some.inj hs1]
            exact A.reaches_refl _
          have hsr_j : A.StrictlyReaches (completeEval hcomp p (w.take j))
              (completeEval hcomp q₀ (w.take j)) := (A.strictlyReaches_iff).mpr ⟨hreach_j, hne_j⟩
          let Φ : PartialDFA.TwoTuplePath A := ⟨⟨_, _, hsr_j⟩, [], fun i hi => by
            have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
            subst hi0
            exact ⟨_, _, by simp, by simp, hsr_j⟩⟩
          have hsemi : Φ.IsSCCSemirestrictedPath := by
            rw [PartialDFA.TwoTuplePath.isSCCSemirestrictedPath_iff]
            have hfin : Φ.finish = Φ.start := by
              rw [PartialDFA.TwoTuplePath.finish_eq_nodeAt, ← Φ.nodeAt_zero]
              exact Φ.nodeAt_congr (by rw [Φ.length_eq]; rfl) le_rfl (Nat.zero_le _)
            refine ⟨w[j]'hjlt, ?_, ?_⟩
            · rw [hfin]
              change ¬ A.OptReaches (A.step (completeEval hcomp p (w.take j)) (w[j]'hjlt))
                (A.step (completeEval hcomp q₀ (w.take j)) (w[j]'hjlt))
              rw [completeEval_take_succ hcomp p w j hjlt,
                completeEval_take_succ hcomp q₀ w j hjlt, A.optReaches_some_some]
              exact hnot_next
            · rw [hfin]
              change A.OptReaches (A.step (completeEval hcomp q₀ (w.take j)) (w[j]'hjlt))
                (some (completeEval hcomp q₀ (w.take j)))
              rw [completeEval_take_succ hcomp q₀ w j hjlt, A.optReaches_some_some]
              have hto_end : A.Reaches (completeEval hcomp q₀ (w.take (j + 1)))
                  (completeEval hcomp q₀ w) :=
                (A.reaches_iff).mpr ⟨w.drop (j + 1), evalFrom_completeEval_drop hcomp q₀ w (j + 1)⟩
              have hto_q₀ : A.Reaches (completeEval hcomp q₀ w) q₀ := by
                have h1 : A.evalFrom q₀ w = (v * u).toFun q₀ := evalFrom_semigpWord (v * u) q₀
                rw [evalFrom_eq_some_completeEval hcomp] at h1
                rw [PartialDFA.TransitionSemigroup.mul_toFun, ← h1, Option.bind_some] at hvu_uv
                exact A.reaches_of_action hvu_uv
              have hto_j : A.Reaches q₀ (completeEval hcomp q₀ (w.take j)) :=
                (A.reaches_iff).mpr ⟨w.take j, evalFrom_eq_some_completeEval hcomp q₀ (w.take j)⟩
              exact A.reaches_trans hto_end (A.reaches_trans hto_q₀ hto_j)
          have hlt0 := hno_semi Φ hsemi
          omega
        apply PartialDFA.TransitionSemigroup.ext
        funext p
        have h1 : (y * z).toFun p = some (completeEval hcomp p (semigpWord (y * z))) := by
          rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
        have h2 : (z * y).toFun p = some (completeEval hcomp p (semigpWord (z * y))) := by
          rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
        rw [h1, h2]
        congr 1
        by_contra hne
        have hscc : A.SameSCC (completeEval hcomp p (semigpWord (y * z)))
            (completeEval hcomp p (semigpWord (z * y))) :=
          (A.sameSCC_iff).mpr ⟨hone p z y, hone p y z⟩
        have hsr : A.StrictlyReaches (completeEval hcomp p (semigpWord (y * z)))
            (completeEval hcomp p (semigpWord (z * y))) :=
          (A.strictlyReaches_iff).mpr ⟨hone p z y, hne⟩
        let Φ : PartialDFA.TwoTuplePath A := ⟨⟨_, _, hsr⟩, [], fun i hi => by
          have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
          subst hi0
          exact ⟨_, _, by simp, by simp, hsr⟩⟩
        have hres : Φ.IsSCCRestrictedPath := by
          rw [PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff]
          intro i hi
          have h0 : Φ.length = 0 := by rw [Φ.length_eq]; rfl
          have hi0 : i = 0 := by omega
          subst hi0; rw [Φ.nodeAt_zero]
          exact ⟨A.sameSCC_refl _, hscc⟩
        have hlt0 := hno_res Φ hres
        omega
    | succ d =>
      -- `k = d + 2 ≥ 2`.
      rw [satisfiesBeta_iff_xyxzx (by omega)]
      intro x hx y z
      have h38 : ∀ u v : PartialDFA.TransitionSemigroup A,
          x * u * x * v * x = x * u * x * v * x * u * x := fun u v =>
        lemma_3_8 (by omega) (fun Φ hres hlen => by have := hno_res Φ hres; omega) hxyx hx u v
      rcases inSemigroupPower_iff.mp hx with ⟨xs, hxs, hxs_len, rfl⟩
      let x := listProd xs hxs
      let wx := (xs.map semigpWord).flatten
      have hwx_eval : ∀ q : Q, A.evalFrom q wx = x.toFun q := evalFrom_listProd_semigpWord xs hxs
      have hwx_len : d + 1 ≤ wx.length := le_trans hxs_len (length_flatten_semigpWord xs)
      -- One-sided reachability: `p · x · v · x · u · x ⪰ p · x · u · x · v · x`!
      have hone : ∀ (p : Q) (u v : PartialDFA.TransitionSemigroup A),
          A.Reaches (completeEval hcomp p (semigpWord (x * v * x * u * x)))
            (completeEval hcomp p (semigpWord (x * u * x * v * x))) := by
        intro p u v
        obtain ⟨hvxv, h_dup_v, _⟩ := xyx_consequences hxyx hx u v
        have h38_uv : x * u * x * v * x = x * u * x * v * x * u * x := h38 u v
        let u₀ := completeEval hcomp p (semigpWord (x * u * x * v * x * v))
        let q_v := completeEval hcomp p (semigpWord (x * v * x * v))
        let r₁ := completeEval hcomp p (semigpWord (x * u * x * v * x))
        let r₂ := completeEval hcomp p (semigpWord (x * v * x * u * x))
        have hu₀_eq : (x * u * x * v * x * v).toFun p = some u₀ := by
          rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
        have hqv_eq : (x * v * x * v).toFun p = some q_v := by
          rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
        have hr₁_eq : (x * u * x * v * x).toFun p = some r₁ := by
          rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
        have hr₂_eq : (x * v * x * u * x).toFun p = some r₂ := by
          rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
        have hu₀_x : x.toFun u₀ = some r₁ := by
          have h1 : ((x * u * x * v * x * v) * x).toFun p = some r₁ := by
            have heq : (x * u * x * v * x * v) * x = x * u * x * v * x := by
              simpa [x, mul_assoc] using h_dup_v.symm
            rw [heq, hr₁_eq]
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₀_eq, Option.bind_some] at h1
          exact h1
        have hu₀_xv : (x * v).toFun u₀ = some u₀ := by
          have h1 : ((x * u * x * v * x * v) * (x * v)).toFun p = some u₀ := by
            have heq : (x * u * x * v * x * v) * (x * v) = x * u * x * v * x * v := by
              calc
                (x * u * x * v * x * v) * (x * v) = (x * u * x * v * x * v * x) * v := by
                  simp [mul_assoc]
                _ = (x * u * x * v * x) * v := congrArg (· * v) h_dup_v.symm
                _ = x * u * x * v * x * v := rfl
            rw [heq, hu₀_eq]
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₀_eq, Option.bind_some] at h1
          exact h1
        have hqv_xv : (x * v).toFun q_v = some q_v := by
          have h1 : ((x * v * x * v) * (x * v)).toFun p = some q_v := by
            have heq : (x * v * x * v) * (x * v) = x * v * x * v := by
              calc
                (x * v * x * v) * (x * v) = (x * v * x * v * x) * v := by simp [mul_assoc]
                _ = (x * v * x) * v := congrArg (· * v) hvxv.symm
                _ = x * v * x * v := rfl
            rw [heq, hqv_eq]
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hqv_eq, Option.bind_some] at h1
          exact h1
        have hqv_xux : (x * u * x).toFun q_v = some r₂ := by
          have h1 : ((x * v * x * v) * (x * u * x)).toFun p = some r₂ := by
            have heq : (x * v * x * v) * (x * u * x) = x * v * x * u * x := by
              calc
                (x * v * x * v) * (x * u * x) = (x * v * x * v * x) * (u * x) := by
                  simp [mul_assoc]
                _ = (x * v * x) * (u * x) := congrArg (· * (u * x)) hvxv.symm
                _ = x * v * x * u * x := by simp [mul_assoc]
            rw [heq, hr₂_eq]
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hqv_eq, Option.bind_some] at h1
          exact h1
        have hu₀_xux : (x * u * x).toFun u₀ = some r₁ := by
          have h1 : ((x * u * x * v * x * v) * (x * u * x)).toFun p = some r₁ := by
            have heq : (x * u * x * v * x * v) * (x * u * x) = x * u * x * v * x := by
              calc
                (x * u * x * v * x * v) * (x * u * x)
                    = (x * u * x * v * x * v * x) * (u * x) := by simp [mul_assoc]
                _ = (x * u * x * v * x) * (u * x) := congrArg (· * (u * x)) h_dup_v.symm
                _ = x * u * x * v * x * u * x := by simp [mul_assoc]
                _ = x * u * x * v * x := h38_uv.symm
            rw [heq, hr₁_eq]
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hu₀_eq, Option.bind_some] at h1
          exact h1
        have hr₁_v : v.toFun r₁ = some u₀ := by
          have h1 := hu₀_eq
          rw [PartialDFA.TransitionSemigroup.mul_toFun, hr₁_eq, Option.bind_some] at h1
          exact h1
        by_cases heq_qv : q_v = u₀
        · -- Subcase A: `q_v = u₀`, so `r₂ = q_v · x u x = u₀ · x u x = r₁`!
          change A.Reaches r₂ r₁
          rw [heq_qv, hu₀_xux] at hqv_xux
          rw [Option.some.inj hqv_xux]
          exact A.reaches_refl _
        · by_cases hreach_qv : A.Reaches q_v u₀
          · -- Subcase C: `q_v ≻ u₀`, common right unit `x * v` → Lemma 3.1a!
            have hsr : A.StrictlyReaches q_v u₀ := (A.strictlyReaches_iff).mpr ⟨hreach_qv, heq_qv⟩
            have hscc : A.InTwoTupleSCC ⟨q_v, u₀, hsr⟩ :=
              (A.inTwoTupleSCC_iff).mpr
                ⟨x * v, (A.hasRightUnit_iff).mpr hqv_xv, (A.hasRightUnit_iff).mpr hu₀_xv⟩
            have hopt_u₀ : A.OptReaches ((x * u * x).toFun u₀) (some u₀) := by
              rw [hu₀_xux, A.optReaches_some_some]
              exact A.reaches_of_action hr₁_v
            have hopt_qv := (hkmm'.2 hscc (x * u * x)).mpr hopt_u₀
            rw [hqv_xux, A.optReaches_some_some] at hopt_qv
            exact A.reaches_trans hopt_qv (A.reaches_of_action hu₀_x)
          · -- Subcase B: `q_v ⋡ u₀` → construct an `SCC`-semirestricted path of length `≥ d + 1`!
            exfalso
            let W := wx ++ semigpWord (v * x * v)
            have hW_p : completeEval hcomp p W = q_v := by
              apply Option.some.inj
              rw [← evalFrom_eq_some_completeEval, A.evalFrom_append, hwx_eval]
              have h1 : ((x.toFun p).bind fun q' => A.evalFrom q' (semigpWord (v * x * v))) =
                  (x * (v * x * v)).toFun p := by
                simp only [evalFrom_semigpWord]
                exact (PartialDFA.TransitionSemigroup.mul_toFun x (v * x * v) p).symm
              rw [h1]
              have heq : x * (v * x * v) = x * v * x * v := by simp [mul_assoc]
              rw [heq, hqv_eq]
            have hW_u₀ : completeEval hcomp u₀ W = u₀ := by
              apply Option.some.inj
              rw [← evalFrom_eq_some_completeEval, A.evalFrom_append, hwx_eval, hu₀_x,
                Option.bind_some, evalFrom_semigpWord]
              have h1 : (v * x * v).toFun r₁ = some u₀ := by
                have heq : v * x * v = v * (x * v) := by simp [mul_assoc]
                rw [heq, PartialDFA.TransitionSemigroup.mul_toFun, hr₁_v, Option.bind_some, hu₀_xv]
              exact h1
            have hreach_wx : ∀ i ≤ wx.length,
                A.Reaches (completeEval hcomp p (W.take i)) (completeEval hcomp u₀ (W.take i)) := by
              intro i hi
              have hti : W.take i = wx.take i := List.take_append_of_le_length hi
              rw [hti]
              have h1 : A.Reaches (completeEval hcomp p (wx.take i)) (completeEval hcomp p wx) :=
                (A.reaches_iff).mpr ⟨wx.drop i, evalFrom_completeEval_drop hcomp p wx i⟩
              have h2 : A.Reaches (completeEval hcomp p wx) u₀ := by
                have hpx : A.evalFrom p wx = x.toFun p := hwx_eval p
                rw [evalFrom_eq_some_completeEval hcomp] at hpx
                have heq : x * u * x * v * x * v = x * (u * x * v * x * v) := by simp [mul_assoc]
                rw [heq, PartialDFA.TransitionSemigroup.mul_toFun, ← hpx,
                  Option.bind_some] at hu₀_eq
                exact A.reaches_of_action hu₀_eq
              have h3 : A.Reaches u₀ (completeEval hcomp u₀ (wx.take i)) :=
                (A.reaches_iff).mpr ⟨wx.take i, evalFrom_eq_some_completeEval hcomp u₀ (wx.take i)⟩
              exact A.reaches_trans h1 (A.reaches_trans h2 h3)
            have hnot_end : ¬ A.Reaches (completeEval hcomp p (W.take W.length))
                (completeEval hcomp u₀ (W.take W.length)) := by
              rw [List.take_length, hW_p, hW_u₀]
              exact hreach_qv
            obtain ⟨j, hjge, hjlt, hall_j, hnot_next⟩ :=
              exists_first_break (P := fun i =>
                A.Reaches (completeEval hcomp p (W.take i)) (completeEval hcomp u₀ (W.take i)))
                (by simp [W] : wx.length ≤ W.length) (hreach_wx wx.length le_rfl) hnot_end
            have hall : ∀ i ≤ j,
                A.Reaches (completeEval hcomp p (W.take i)) (completeEval hcomp u₀ (W.take i)) := by
              intro i hi
              by_cases hiw : i ≤ wx.length
              · exact hreach_wx i hiw
              · exact hall_j i (by omega) hi
            have hne_all : ∀ i ≤ j,
                completeEval hcomp p (W.take i) ≠ completeEval hcomp u₀ (W.take i) := by
              intro i hi heq
              apply hnot_next
              have hsplit : W.take (j + 1) = W.take i ++ (W.take (j + 1)).drop i := by
                have h1 := (List.take_append_drop i (W.take (j + 1))).symm
                rw [List.take_take, Nat.min_eq_left (by omega)] at h1
                exact h1
              rw [hsplit, completeEval_append, completeEval_append, heq]
              exact A.reaches_refl _
            have hvalid : ∀ i ≤ (W.take j).length, ∃ a b : Q,
                A.evalFrom p ((W.take j).take i) = some a ∧
                A.evalFrom u₀ ((W.take j).take i) = some b ∧
                A.StrictlyReaches a b := by
              intro i hi
              have hij : i ≤ j := by
                have hlen : (W.take j).length = j := List.length_take_of_le (by omega)
                omega
              rw [List.take_take, Nat.min_eq_left hij]
              exact ⟨completeEval hcomp p (W.take i), completeEval hcomp u₀ (W.take i),
                evalFrom_eq_some_completeEval hcomp p (W.take i),
                evalFrom_eq_some_completeEval hcomp u₀ (W.take i),
                (A.strictlyReaches_iff).mpr ⟨hall i hij, hne_all i hij⟩⟩
            have hsr0 : A.StrictlyReaches p u₀ := by
              have h1 := hall 0 (Nat.zero_le j)
              have h2 := hne_all 0 (Nat.zero_le j)
              rw [List.take_zero, completeEval_nil, completeEval_nil] at h1 h2
              exact (A.strictlyReaches_iff).mpr ⟨h1, h2⟩
            let Φ : PartialDFA.TwoTuplePath A := ⟨⟨p, u₀, hsr0⟩, W.take j, hvalid⟩
            have hΦ_len : Φ.length = j := by
              rw [Φ.length_eq]; exact List.length_take_of_le (by omega)
            have hΦ_fin_fst : Φ.finish.fst = completeEval hcomp p (W.take j) := by
              have h1 := Φ.finish_fst_eq
              change A.evalFrom p (W.take j) = some Φ.finish.fst at h1
              rw [evalFrom_eq_some_completeEval] at h1
              exact (Option.some.inj h1).symm
            have hΦ_fin_snd : Φ.finish.snd = completeEval hcomp u₀ (W.take j) := by
              have h1 := Φ.finish_snd_eq
              change A.evalFrom u₀ (W.take j) = some Φ.finish.snd at h1
              rw [evalFrom_eq_some_completeEval] at h1
              exact (Option.some.inj h1).symm
            have hsemi : Φ.IsSCCSemirestrictedPath := by
              rw [PartialDFA.TwoTuplePath.isSCCSemirestrictedPath_iff]
              refine ⟨W[j]'hjlt, ?_, ?_⟩
              · rw [hΦ_fin_fst, hΦ_fin_snd, completeEval_take_succ hcomp p W j hjlt,
                  completeEval_take_succ hcomp u₀ W j hjlt, A.optReaches_some_some]
                exact hnot_next
              · rw [hΦ_fin_snd, completeEval_take_succ hcomp u₀ W j hjlt]
                change A.OptReaches (some (completeEval hcomp u₀ (W.take (j + 1)))) (some u₀)
                rw [A.optReaches_some_some]
                refine (A.reaches_iff).mpr ⟨W.drop (j + 1), ?_⟩
                conv_rhs => rw [← hW_u₀]
                exact evalFrom_completeEval_drop hcomp u₀ W (j + 1)
            have hlt := hno_semi Φ hsemi
            omega
      -- Combine both directions and unite via `hno_res`!
      apply PartialDFA.TransitionSemigroup.ext
      funext p
      let r₁ := completeEval hcomp p (semigpWord (x * y * x * z * x))
      let r₂ := completeEval hcomp p (semigpWord (x * z * x * y * x))
      have h1 : (x * y * x * z * x).toFun p = some r₁ := by
        rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
      have h2 : (x * z * x * y * x).toFun p = some r₂ := by
        rw [← evalFrom_semigpWord, evalFrom_eq_some_completeEval]
      rw [h1, h2]
      congr 1
      by_contra hne_r
      have hscc_r : A.SameSCC r₁ r₂ := (A.sameSCC_iff).mpr ⟨hone p z y, hone p y z⟩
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
          have hΨ_res : (Ψ.take (d + 1) hΨ_len).IsSCCRestrictedPath := by
            rw [PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff]
            intro i hi
            rw [Ψ.take_nodeAt (d + 1) hΨ_len i hi, Ψ.take_start]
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
            exact ⟨A.sameSCC_trans hscc_u1 (A.sameSCC_symm ha_scc),
              A.sameSCC_trans hscc_u1 (A.sameSCC_symm hb_scc)⟩
          have hlt := hno_res (Ψ.take (d + 1) hΨ_len) hΨ_res
          simp only [PartialDFA.TwoTuplePath.take_length] at hlt
          omega

/-- **Lemma 4.1 (`main.tex:674-685`)** for a complete finite locally testable automaton. -/
theorem lemma_4_1 [Finite Q] {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {k : ℕ} (hk : 1 ≤ k)
    (hno_res : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath → Φ.length < k - 1)
    (hno_semi : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCSemirestrictedPath → Φ.length < k - 1)
    (hxyx : SatisfiesXYX k (PartialDFA.TransitionSemigroup A)) :
    SatisfiesBeta k (PartialDFA.TransitionSemigroup A) :=
  lemma_4_1_of_satisfiesKMM hcomp (satisfiesKMM_of_isLocallyTestable hlt) hk hno_res hno_semi hxyx

/-! ## Lemma 4.2 and Theorem 4.3 -/

/-- Helper for **Lemma 4.2**: on a complete automaton, failure of `α_r` for `n`-testability
produces an `R`-periodic path (`R ≥ r ≥ 1`) of length `n - 1 + R`. -/
private theorem exists_rPeriodic_of_not_satisfiesAlpha {A : PartialDFA α Q} (hcomp : A.IsComplete)
    {n r : ℕ} (hr : 1 ≤ r)
    (hnot : ¬ SatisfiesAlpha n r (PartialDFA.TransitionSemigroup A)) :
    ∃ (R : ℕ) (Φ : PartialDFA.TwoTuplePath A),
      1 ≤ R ∧ Φ.IsRPeriodicPath R ∧ Φ.length = n - 1 + R := by
  classical
  rw [satisfiesAlpha_iff] at hnot
  push Not at hnot
  obtain ⟨xs, hxs, hlen, hne⟩ := hnot
  have hex_q : ∃ q : Q,
      (mulList (powSucc (listProd xs hxs) ((n - 1) / r)) (xs.take ((n - 1) % r))).toFun q ≠
        (mulList (powSucc (listProd xs hxs) ((n - 1) / r + 1))
          (xs.take ((n - 1) % r))).toFun q := by
    by_contra hall
    push Not at hall
    exact hne (PartialDFA.TransitionSemigroup.ext (funext hall))
  obtain ⟨q, hq_ne⟩ := hex_q
  let m := (n - 1) / r
  let p := (n - 1) % r
  have hmp : m * r + p = n - 1 := by
    have := Nat.div_add_mod (n - 1) r; rw [Nat.mul_comm] at this; exact this
  have hp_lt : p < r := Nat.mod_lt _ hr
  let w : List α := (xs.map semigpWord).flatten
  let wp : List α := ((xs.take p).map semigpWord).flatten
  let R := w.length
  let P := wp.length
  let W := listProd xs hxs
  have hW_eval : ∀ x : Q, A.evalFrom x w = W.toFun x := evalFrom_listProd_semigpWord xs hxs
  have hR_ge : r ≤ R := by rw [← hlen]; exact length_flatten_semigpWord xs
  have hR_pos : 1 ≤ R := by omega
  have hP_ge : p ≤ P := by
    have htp : (xs.take p).length = p := List.length_take_of_le (by omega)
    rw [← htp]; exact length_flatten_semigpWord (xs.take p)
  have hwp_pref : wp <+: w := by
    refine ⟨((xs.drop p).map semigpWord).flatten, ?_⟩
    rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
  have hlen_rep : ∀ k : ℕ, (List.replicate k w).flatten.length = k * R := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm, R]
  have heval_rep_wp : ∀ (k : ℕ) (x : Q),
      A.evalFrom x ((List.replicate (k + 1) w).flatten ++ wp) =
        (mulList (powSucc W k) (xs.take p)).toFun x := by
    intro k x
    rw [A.evalFrom_append, evalFrom_replicate_semigpWord w W hW_eval k x]
    cases htp : xs.take p with
    | nil =>
      have hwp0 : wp = [] := by simp [wp, htp]
      rw [hwp0, mulList_nil]
      cases hval : (powSucc W k).toFun x <;> simp
    | cons a t =>
      have hne_tp : xs.take p ≠ [] := by rw [htp]; exact List.cons_ne_nil _ _
      rw [mulList_eq_mul_listProd (powSucc W k) (a :: t) (List.cons_ne_nil a t),
        PartialDFA.TransitionSemigroup.mul_toFun]
      cases (powSucc W k).toFun x with
      | none => rfl
      | some x' =>
        have h1 := evalFrom_listProd_semigpWord (xs.take p) hne_tp x'
        have h2 := listProd_congr htp hne_tp (List.cons_ne_nil a t)
        rw [h2] at h1
        exact h1
  let word := (List.replicate (m + 1) w).flatten ++ wp
  have hword_len : word.length = (m + 1) * R + P := by rw [List.length_append, hlen_rep]
  have hget_word : ∀ i (hi : i < word.length),
      word[i]'hi = w[i % R]'(Nat.mod_lt _ hR_pos) := by
    intro i hi
    rcases hwp_pref with ⟨w', hw'⟩
    have hpref : word <+: (List.replicate (m + 2) w).flatten := by
      refine ⟨w', ?_⟩
      calc
        word ++ w' = (List.replicate (m + 1) w).flatten ++ (wp ++ w') := by
          simp [word, List.append_assoc]
        _ = (List.replicate (m + 1) w).flatten ++ w := by rw [hw']
        _ = (List.replicate (m + 2) w).flatten := by
          simp [List.replicate_succ', List.flatten_append]
    rcases hpref with ⟨z, hz⟩
    have hget_rep : ∀ (k j : ℕ) (hj : j < (List.replicate k w).flatten.length),
        (List.replicate k w).flatten[j]'hj = w[j % R]'(Nat.mod_lt _ hR_pos) := by
      intro k
      induction k with
      | zero => intro j hj; simp at hj
      | succ k ih =>
        intro j hj
        simp only [List.replicate_succ, List.flatten_cons]
        by_cases hltw : j < w.length
        · rw [List.getElem_append_left hltw]
          congr 1; exact (Nat.mod_eq_of_lt hltw).symm
        · push Not at hltw
          rw [List.getElem_append_right hltw]
          have hsub : j - w.length < (List.replicate k w).flatten.length := by
            simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hj; omega
          rw [ih (j - w.length) hsub]
          congr 1
          have hadd : j = (j - R) + R := (Nat.sub_add_cancel hltw).symm
          conv_rhs => rw [hadd, Nat.add_mod_right]
    have h1 : (List.replicate (m + 2) w).flatten[i]'(by
        rw [← hz]; simp [List.length_append]; omega) = word[i]'hi := by
      simp only [← hz]
      exact List.getElem_append_left hi
    have h2 := hget_rep (m + 2) i (by rw [← hz]; simp [List.length_append]; omega)
    exact h1.symm.trans h2
  have hword_per : ∀ i (hi : i + R < word.length),
      word[i + R]'hi = word[i]'(by omega) := by
    intro i hi
    rw [hget_word (i + R) hi, hget_word i (by omega)]
    congr 1
    exact Nat.add_mod_right i R
  have hword_take_R : word.take R = w := by
    have hsplit : word = w ++ ((List.replicate m w).flatten ++ wp) := by
      simp [word, List.replicate_succ, List.flatten_cons, List.append_assoc]
    rw [hsplit, List.take_left]
  have hword_shift : ∀ i ≤ word.length,
      (w ++ word).take (i + R) = w ++ word.take i := by
    intro i hi
    rw [List.take_append, List.take_of_length_le (Nat.le_add_left R i)]
    change w ++ word.take (i + R - R) = w ++ word.take i
    rw [Nat.add_sub_cancel]
  have hword_take_shift : ∀ i (hi : i + R ≤ word.length),
      word.take (i + R) = w ++ word.take i := by
    intro i hi
    apply List.ext_getElem
    · rw [List.length_take_of_le hi, List.length_append, List.length_take_of_le (by omega)]
      change i + R = R + i; omega
    · intro t ht1 ht2
      simp only [List.length_take] at ht1
      rw [List.getElem_take]
      by_cases hlt : t < R
      · rw [List.getElem_append_left hlt, hget_word t (by omega)]
        congr 1; exact Nat.mod_eq_of_lt hlt
      · push Not at hlt
        rw [List.getElem_append_right hlt, List.getElem_take, hget_word t (by omega),
          hget_word (t - R) (by omega)]
        congr 1
        have hadd : t = (t - R) + R := (Nat.sub_add_cancel hlt).symm
        conv_lhs => rw [hadd, Nat.add_mod_right]
  let qR := completeEval hcomp q w
  have hqR_eq : A.evalFrom q w = some qR := evalFrom_eq_some_completeEval hcomp q w
  have hvalid : ∀ i ≤ word.length, ∃ a b : Q,
      A.evalFrom q (word.take i) = some a ∧
      A.evalFrom qR (word.take i) = some b ∧
      A.StrictlyReaches a b := by
    intro i hi
    refine ⟨completeEval hcomp q (word.take i), completeEval hcomp qR (word.take i),
      evalFrom_eq_some_completeEval hcomp q (word.take i),
      evalFrom_eq_some_completeEval hcomp qR (word.take i), (A.strictlyReaches_iff).mpr ⟨?_, ?_⟩⟩
    · -- `q · word.take i ⪰ qR · word.take i` because `w ++ word.take i = word.take i ++ drop ...`!
      have h1 : A.evalFrom (completeEval hcomp q (word.take i)) ((w ++ word.take i).drop i) =
          some (completeEval hcomp qR (word.take i)) := by
        have hpref : (w ++ word.take i).take i = word.take i := by
          apply List.ext_getElem
          · rw [List.length_take_of_le (by simp [List.length_append]; omega),
              List.length_take_of_le hi]
          · intro t ht1 ht2
            simp only [List.length_take] at ht2
            rw [List.getElem_take, List.getElem_take]
            by_cases hlt : t < R
            · rw [List.getElem_append_left hlt, hget_word t (by omega)]
              congr 1; exact (Nat.mod_eq_of_lt hlt).symm
            · push Not at hlt
              rw [List.getElem_append_right hlt, List.getElem_take, hget_word t (by omega),
                hget_word (t - R) (by omega)]
              congr 1
              have hadd : t = (t - R) + R := (Nat.sub_add_cancel hlt).symm
              conv_rhs => rw [hadd, Nat.add_mod_right]
        have hsplit : w ++ word.take i = word.take i ++ (w ++ word.take i).drop i := by
          conv_lhs => rw [← List.take_append_drop i (w ++ word.take i)]
          rw [hpref]
        have heval : A.evalFrom q (w ++ word.take i) =
            some (completeEval hcomp qR (word.take i)) := by
          rw [A.evalFrom_append, hqR_eq, Option.bind_some, evalFrom_eq_some_completeEval]
        rw [hsplit, A.evalFrom_append, evalFrom_eq_some_completeEval, Option.bind_some] at heval
        exact heval
      exact (A.reaches_iff).mpr ⟨_, h1⟩
    · intro heq
      apply hq_ne
      rw [← heval_rep_wp m q, ← heval_rep_wp (m + 1) q]
      have hww : (List.replicate (m + 2) w).flatten ++ wp = w ++ word := by
        simp [word, List.replicate_succ, List.flatten_cons, List.append_assoc]
      rw [hww]
      change A.evalFrom q word = A.evalFrom q (w ++ word)
      have h1 : A.evalFrom q word =
          A.evalFrom (completeEval hcomp q (word.take i)) (word.drop i) := by
        conv_lhs => rw [← List.take_append_drop i word]
        rw [A.evalFrom_append, evalFrom_eq_some_completeEval, Option.bind_some]
      have h2 : A.evalFrom q (w ++ word) =
          A.evalFrom (completeEval hcomp qR (word.take i)) (word.drop i) := by
        rw [A.evalFrom_append, hqR_eq, Option.bind_some]
        conv_lhs => rw [← List.take_append_drop i word]
        rw [A.evalFrom_append, evalFrom_eq_some_completeEval, Option.bind_some]
      rw [h1, h2, heq]
  have hsr0 : A.StrictlyReaches q qR := by
    obtain ⟨a, b, ha, hb, hsr⟩ := hvalid 0 (Nat.zero_le _)
    simp only [List.take_zero, PartialDFA.evalFrom_nil, Option.some.injEq] at ha hb
    rwa [ha, hb]
  let Φ : PartialDFA.TwoTuplePath A := ⟨⟨q, qR, hsr0⟩, word, hvalid⟩
  have hΦ_len : Φ.length = (m + 1) * R + P := by rw [Φ.length_eq]; exact hword_len
  have hΦ_per : Φ.IsRPeriodicPath R := by
    rw [PartialDFA.TwoTuplePath.isRPeriodicPath_iff]
    refine ⟨hR_pos, ?_, ?_⟩
    · intro i hi
      have h1 := Φ.nodeAt_fst_eq (i + R) hi
      have h2 := Φ.nodeAt_snd_eq i (by omega)
      change A.evalFrom q (word.take (i + R)) = _ at h1
      change A.evalFrom qR (word.take i) = _ at h2
      rw [hword_take_shift i (by omega), A.evalFrom_append, hqR_eq, Option.bind_some, h2] at h1
      exact Option.some.inj h1.symm
    · intro i hi
      exact hword_per i (by omega)
  have hle : n - 1 + R ≤ Φ.length := by
    have hmul : m * r ≤ m * R := Nat.mul_le_mul_left m hR_ge
    have : (m + 1) * R = m * R + R := by rw [Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨R, Φ.take (n - 1 + R) hle, hR_pos, hΦ_per.take hle, by simp⟩

/-- **Lemma 4.2 (`main.tex:738-748`, general bound form for all `n ≥ 1`)**: if `A` is a complete
finite locally testable automaton whose 2-tuple graph `ΓΓ` contains no `r`-periodic path of length
`≥ n - 1 + r` (for any `r ≥ 1`), no `SCC`-restricted path of length `≥ n - 1`, and no
`SCC`-semirestricted path of length `≥ n - 1`, then both `TransitionSemigroup A` and `A` are
`n`-testable. -/
theorem lemma_4_2 [Finite Q] {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {n : ℕ} (hn : 1 ≤ n)
    (hno_per : ∀ (r : ℕ) (Φ : PartialDFA.TwoTuplePath A),
      1 ≤ r → Φ.IsRPeriodicPath r → Φ.length < n - 1 + r)
    (hno_res : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath → Φ.length < n - 1)
    (hno_semi : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCSemirestrictedPath → Φ.length < n - 1) :
    IsKTestableSemigroup n (PartialDFA.TransitionSemigroup A) ∧
      PartialDFA.IsKTestableAutomaton n A := by
  have hα : SatisfiesAlphaAll n (PartialDFA.TransitionSemigroup A) := by
    rw [satisfiesAlphaAll_iff]
    intro r hr _
    by_contra hnot
    obtain ⟨R, Φ, hR, hper, hlen⟩ := exists_rPeriodic_of_not_satisfiesAlpha hcomp hr hnot
    have hlt' := hno_per R Φ hR hper
    omega
  have hxyx : SatisfiesXYX n (PartialDFA.TransitionSemigroup A) :=
    satisfiesXYX_of_satisfiesAlpha hn (satisfiesAlphaAll_iff.mp hα n hn le_rfl)
  have hβ : SatisfiesBeta n (PartialDFA.TransitionSemigroup A) :=
    lemma_4_1 hcomp hlt hn hno_res hno_semi hxyx
  exact ⟨isKTestableSemigroup_iff_identities.mpr ⟨hn, hα, hβ⟩,
    isKTestableAutomaton_of_identities hn hα hβ⟩

/-- **Lemma 4.2 (`main.tex:738-748`, exact `max(k, l, m) + 1` statement)**. -/
theorem lemma_4_2_max [Finite Q] {A : PartialDFA α Q} (hcomp : A.IsComplete)
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {k l m n : ℕ} (hn : max (max k l) m + 1 < n)
    (hk : ∀ (r : ℕ) (Φ : PartialDFA.TwoTuplePath A),
      1 ≤ r → Φ.IsRPeriodicPath r → Φ.length ≤ k + r)
    (hl : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath → Φ.length ≤ l)
    (hm : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCSemirestrictedPath → Φ.length ≤ m) :
    IsKTestableSemigroup n (PartialDFA.TransitionSemigroup A) ∧
      PartialDFA.IsKTestableAutomaton n A := by
  refine lemma_4_2 hcomp hlt (by omega) ?_ ?_ ?_
  · intro r Φ hr hper; have := hk r Φ hr hper; omega
  · intro Φ hres; have := hl Φ hres; omega
  · intro Φ hsemi; have := hm Φ hsemi; omega

/-- **Theorem 4.3 (`main.tex:774-784`, combined maximum form)**: for a complete finite reduced
locally testable DFA `A`, if `k`, `l`, `m` upper-bound the `r`-periodic offsets, `SCC`-restricted
lengths, and `SCC`-semirestricted lengths respectively, and `M = max(k, l, m)` is attained by at
least one of the three classes, then `A` is precisely `(M + 2)`-testable. -/
theorem theorem_4_3 {α : Type u} {Q : Type u} [Finite Q] {A : PartialDFA α Q}
    (hcomp : A.IsComplete) (hred : A.IsReduced) (hlt : A.IsLocallyTestableAutomaton)
    {k l m : ℕ}
    (hk : ∀ (r : ℕ) (Φ : PartialDFA.TwoTuplePath A),
      1 ≤ r → Φ.IsRPeriodicPath r → Φ.length ≤ k + r)
    (hl : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath → Φ.length ≤ l)
    (hm : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCSemirestrictedPath → Φ.length ≤ m)
    (hatt :
      (∃ (r : ℕ) (Φ : PartialDFA.TwoTuplePath A),
        1 ≤ r ∧ Φ.IsRPeriodicPath r ∧ Φ.length = max (max k l) m + r) ∨
      (∃ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath ∧ Φ.length = max (max k l) m) ∨
      (∃ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCSemirestrictedPath ∧ Φ.length = max (max k l) m)) :
    PartialDFA.IsPreciselyKTestable (max (max k l) m + 2) A := by
  have hltS := (isLocallyTestableAutomaton_iff_semigroup hred).mp hlt
  set M := max (max k l) m
  rw [PartialDFA.isPreciselyKTestable_iff_of_ge_two (by omega : 2 ≤ M + 2)]
  refine ⟨(lemma_4_2_max hcomp hltS (by omega : M + 1 < M + 2) hk hl hm).2, ?_⟩
  rcases hatt with ⟨r, Φ, hr, hper, hlen⟩ | ⟨Φ, hres, hlen⟩ | ⟨Φ, hsemi, hlen⟩
  · exact lemma_3_3_automaton hred (by omega) hr Φ hper (by omega)
  · exact lemma_3_4_automaton hred hlt (by omega) Φ hres (by omega)
  · exact lemma_3_6_automaton hred (by omega) Φ hsemi (by omega)

/-- **Theorem 4.3 (`main.tex:774-784`, literal three-maxima statement)**: when all three maxima
`k`, `l`, `m` are attained on `ΓΓ`, `A` is precisely `(max(k, l, m) + 2)`-testable. -/
theorem theorem_4_3_exact {α : Type u} {Q : Type u} [Finite Q] {A : PartialDFA α Q}
    (hcomp : A.IsComplete) (hred : A.IsReduced) (hlt : A.IsLocallyTestableAutomaton)
    {k l m : ℕ}
    (hk_ex : ∃ (r : ℕ) (Φ : PartialDFA.TwoTuplePath A),
      1 ≤ r ∧ Φ.IsRPeriodicPath r ∧ Φ.length = k + r)
    (hk_max : ∀ (r : ℕ) (Φ : PartialDFA.TwoTuplePath A),
      1 ≤ r → Φ.IsRPeriodicPath r → Φ.length ≤ k + r)
    (hl_ex : ∃ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath ∧ Φ.length = l)
    (hl_max : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCRestrictedPath → Φ.length ≤ l)
    (hm_ex : ∃ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCSemirestrictedPath ∧ Φ.length = m)
    (hm_max : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.IsSCCSemirestrictedPath → Φ.length ≤ m) :
    PartialDFA.IsPreciselyKTestable (max (max k l) m + 2) A := by
  refine theorem_4_3 hcomp hred hlt hk_max hl_max hm_max ?_
  by_cases h1 : max (max k l) m = k
  · left; rcases hk_ex with ⟨r, Φ, hr, hper, hlen⟩; exact ⟨r, Φ, hr, hper, by omega⟩
  · by_cases h2 : max (max k l) m = l
    · right; left; rcases hl_ex with ⟨Φ, hres, hlen⟩; exact ⟨Φ, hres, by omega⟩
    · have h3 : max (max k l) m = m := by omega
      right; right; rcases hm_ex with ⟨Φ, hsemi, hlen⟩; exact ⟨Φ, hsemi, by omega⟩


end Papers.arxiv_2011_06253
