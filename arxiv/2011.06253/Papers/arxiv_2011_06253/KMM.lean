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

public import Papers.arxiv_2011_06253.Identities
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite Semigroup Idempotents and KMM Necessity Lemmas (Lemmas 3.1 and 3.1a)

This module proves the local semilattice characterization of locally testable semigroups and the
two foundational necessity lemmas of Kim, McNaughton, and McCloskey cited at the beginning of
Section 3 of `arXiv:2011.06253`:

* `exists_idempotent_pow`: every element of a finite semigroup has an idempotent positive power.
* `localSubsemigroup_idempotent` and `localSubsemigroup_comm`: in a locally testable semigroup,
  every local subsemigroup `e S e` (for idempotent `e`) is a semilattice.
* `lemma_3_1` (`main.tex:265-273`, KMM 1989): nodes in the same `SCC` of `Γ` cannot form a node in
  a nontrivial `SCC` of `ΓΓ`.
* `lemma_3_1a` (`main.tex:275-282`, KMM 1991, Lemma 4): if `(p, q)` lies in a nontrivial `SCC` of
  `ΓΓ`, then `p s ⪰ q ↔ q s ⪰ q` for all `s ∈ S(A)`.
-/

public section

universe u v

namespace Papers.arxiv_2011_06253

/-- Every element of a finite semigroup has an idempotent positive power. -/
theorem exists_idempotent_pow {S : Type*} [Semigroup S] [Finite S] (x : S) :
    ∃ m : ℕ, powSucc x m * powSucc x m = powSucc x m := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => powSucc x n)
  wlog hij : i < j generalizing i j
  · exact this j i (Ne.symm hne) heq.symm (by omega)
  let d := j - i
  have hd : 1 ≤ d := by omega
  have hshift : ∀ t : ℕ, powSucc x (i + t) = powSucc x (i + t + d) := by
    intro t
    induction t with
    | zero =>
      have h0 : i + 0 + d = j := by omega
      rw [h0, Nat.add_zero]
      exact heq
    | succ t ih =>
      have h1 : i + (t + 1) = (i + t) + 1 := by omega
      have h2 : i + (t + 1) + d = (i + t + d) + 1 := by omega
      rw [h2, h1, powSucc_succ, powSucc_succ, ih]
  have hmul_shift : ∀ r t : ℕ, powSucc x (i + t) = powSucc x (i + t + r * d) := by
    intro r
    induction r with
    | zero => intro t; simp
    | succ r ih =>
      intro t
      have h1 : i + t + (r + 1) * d = (i + (t + r * d)) + d := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h1, ← hshift (t + r * d), ← Nat.add_assoc]
      exact ih t
  let m := (i + 1) * d - 1
  have hm_ge : i ≤ m := by
    have : i + 1 ≤ (i + 1) * d := Nat.le_mul_of_pos_right _ hd
    omega
  refine ⟨m, ?_⟩
  rw [powSucc_add]
  have heq_idx : m + m + 1 = i + (m - i) + (i + 1) * d := by
    have : 1 ≤ (i + 1) * d := Nat.mul_pos (Nat.succ_pos i) hd
    omega
  rw [heq_idx, ← hmul_shift (i + 1) (m - i), Nat.add_sub_of_le hm_ge]

private theorem listProd_replicate_idem {S : Type*} [Semigroup S] {e : S} (he : e * e = e) :
    ∀ n : ℕ, listProd (List.replicate (n + 1) e) (by simp) = e
  | 0 => by simp
  | n + 1 => by
    change listProd (e :: e :: List.replicate n e) (List.cons_ne_nil _ _) = e
    rw [listProd_cons_cons]
    have ih := listProd_replicate_idem he n
    change e * listProd (List.replicate (n + 1) e) (by simp) = e
    rw [ih, he]

/-- In a locally testable semigroup, `e S e` is idempotent for every idempotent `e`. -/
theorem localSubsemigroup_idempotent {S : Type u} [Semigroup S]
    (hlt : IsLocallyTestableSemigroup S) {e : S} (he : e * e = e) (x : S) :
    (e * x * e) * (e * x * e) = e * x * e := by
  rcases isLocallyTestableSemigroup_iff.mp hlt with ⟨k, hk⟩
  obtain ⟨hk1, hα, _⟩ := isKTestableSemigroup_iff_identities.mp hk
  have hxyx := satisfiesXYX_of_satisfiesAlpha hk1 (satisfiesAlphaAll_iff.mp hα k hk1 le_rfl)
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      exact (satisfiesXYX_one_iff.mp hxyx (e * x * e)).symm
    | succ k'' =>
      have hin : InSemigroupPower S (k'' + 1) e :=
        inSemigroupPower_iff.mpr
          ⟨List.replicate (k'' + 1) e, by simp, by simp, listProd_replicate_idem he k''⟩
      have hid := satisfiesXYX_add_two_iff.mp hxyx e hin x
      calc
        (e * x * e) * (e * x * e) = e * x * (e * e) * x * e := by simp [mul_assoc]
        _ = e * x * e * x * e := by rw [he]
        _ = e * x * e := hid.symm

/-- In a locally testable semigroup, `e S e` is commutative for every idempotent `e`. -/
theorem localSubsemigroup_comm {S : Type u} [Semigroup S]
    (hlt : IsLocallyTestableSemigroup S) {e : S} (he : e * e = e) (x y : S) :
    (e * x * e) * (e * y * e) = (e * y * e) * (e * x * e) := by
  rcases isLocallyTestableSemigroup_iff.mp hlt with ⟨k, hk⟩
  obtain ⟨hk1, _, hβ⟩ := isKTestableSemigroup_iff_identities.mp hk
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      simpa [betaTerm_nil] using satisfiesBeta_iff.mp hβ [] rfl (e * x * e) (e * y * e)
    | succ k'' =>
      have hin : InSemigroupPower S (k'' + 1) e :=
        inSemigroupPower_iff.mpr
          ⟨List.replicate (k'' + 1) e, by simp, by simp, listProd_replicate_idem he k''⟩
      have hβ' := (satisfiesBeta_iff_xyxzx (by omega)).mp hβ e hin x y
      calc
        (e * x * e) * (e * y * e) = e * x * (e * e) * y * e := by simp [mul_assoc]
        _ = e * x * e * y * e := by rw [he]
        _ = e * y * e * x * e := hβ'
        _ = e * y * (e * e) * x * e := by rw [he]
        _ = (e * y * e) * (e * x * e) := by simp [mul_assoc]

/-- Right-unit invariance under powers: if `p · e = p`, then `p · e^{m+1} = p`. -/
theorem hasRightUnit_powSucc {α : Type u} {Q : Type v} {A : PartialDFA α Q} {p : Q}
    {e : PartialDFA.TransitionSemigroup A} (he : A.HasRightUnit p e) (m : ℕ) :
    A.HasRightUnit p (powSucc e m) := by
  induction m with
  | zero => simpa [powSucc_zero] using he
  | succ m ih =>
    rw [PartialDFA.hasRightUnit_iff] at he ih ⊢
    rw [powSucc_succ, PartialDFA.TransitionSemigroup.mul_toFun, ih, Option.bind_some, he]

/-- **Lemma 3.1** (`main.tex:265-273`, Kim–McNaughton–McCloskey 1989): if nodes `p, q` belong to
one `SCC` of the state transition graph `Γ` of a locally testable deterministic finite automaton,
then `(p, q)` does not belong to any nontrivial `SCC` of the 2-tuple graph `ΓΓ`. -/
theorem lemma_3_1 {α : Type u} {Q : Type v} [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {p q : Q} (hscc : A.SameSCC p q) (hsr : A.StrictlyReaches p q) :
    ¬ A.InTwoTupleSCC ⟨p, q, hsr⟩ := by
  intro hin
  rcases (A.inTwoTupleSCC_iff).mp hin with ⟨e, hpe, hqe⟩
  obtain ⟨m, hm⟩ := exists_idempotent_pow e
  let f := powSucc e m
  have hf_idem : f * f = f := hm
  have hpf : f.toFun p = some p := (A.hasRightUnit_iff).mp (hasRightUnit_powSucc hpe m)
  have hqf : f.toFun q = some q := (A.hasRightUnit_iff).mp (hasRightUnit_powSucc hqe m)
  have hsr' := (A.strictlyReaches_iff).mp hsr
  have hscc' := (A.sameSCC_iff).mp hscc
  obtain ⟨u, hu⟩ := A.exists_semigroup_of_strictlyReaches hsr
  obtain ⟨v, hv⟩ := A.exists_semigroup_of_strictlyReaches
    ((A.strictlyReaches_iff).mpr ⟨hscc'.2, hsr'.2.symm⟩)
  let g := f * u * f
  let h := f * v * f
  have hpg : g.toFun p = some q := by simp [g, hpf, hu, hqf]
  have hqh : h.toFun q = some p := by simp [h, hqf, hv, hpf]
  have hghg : g * h * g = g * h := by
    calc
      g * h * g = g * (h * g) := mul_assoc _ _ _
      _ = g * (g * h) := by rw [localSubsemigroup_comm hlt hf_idem v u]
      _ = (g * g) * h := (mul_assoc _ _ _).symm
      _ = g * h := by rw [localSubsemigroup_idempotent hlt hf_idem u]
  have hL : (g * h * g).toFun p = some q := by simp [hpg, hqh]
  have hR : (g * h).toFun p = some p := by simp [hpg, hqh]
  rw [hghg] at hL
  rw [hL] at hR
  exact hsr'.2 (Option.some.inj hR).symm

/-- **Lemma 3.1a** (`main.tex:275-282`, Kim–McNaughton–McCloskey 1991, Lemma 4): if `(p, q)`
belongs to a nontrivial `SCC` of `ΓΓ` of a locally testable deterministic finite automaton and `s`
is an arbitrary element of the transition semigroup, then `p s ⪰ q` iff `q s ⪰ q`. -/
theorem lemma_3_1a {α : Type u} {Q : Type v} [Finite Q] {A : PartialDFA α Q}
    (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A))
    {v : PartialDFA.TwoTupleNode A} (hscc : A.InTwoTupleSCC v)
    (s : PartialDFA.TransitionSemigroup A) :
    A.OptReaches (s.toFun v.fst) (some v.snd) ↔ A.OptReaches (s.toFun v.snd) (some v.snd) := by
  rcases (A.inTwoTupleSCC_iff).mp hscc with ⟨e, hpe, hqe⟩
  obtain ⟨m, hm⟩ := exists_idempotent_pow e
  let f := powSucc e m
  have hf_idem : f * f = f := hm
  have hpf : f.toFun v.fst = some v.fst :=
    (A.hasRightUnit_iff).mp (hasRightUnit_powSucc hpe m)
  have hqf : f.toFun v.snd = some v.snd :=
    (A.hasRightUnit_iff).mp (hasRightUnit_powSucc hqe m)
  obtain ⟨w, hw⟩ := A.exists_semigroup_of_strictlyReaches v.reaches
  let g := f * w * f
  have hpg : g.toFun v.fst = some v.snd := by simp [g, hpf, hw, hqf]
  have hqg : g.toFun v.snd = some v.snd := by
    have hgg : g * g = g := localSubsemigroup_idempotent hlt hf_idem w
    have h1 := congrArg (fun x => x.toFun v.fst) hgg
    simpa [hpg] using h1
  rw [PartialDFA.optReaches_iff, PartialDFA.optReaches_iff]
  constructor
  · rintro ⟨r, _, hr, hqeq, ht⟩
    cases hqeq
    rcases (A.reaches_iff).mp ht with ⟨t, ht⟩
    let st : PartialDFA.TransitionSemigroup A :=
      match t with
      | [] => s
      | a :: t' => s * PartialDFA.TransitionSemigroup.ofWord A
          (freeWordOfList (a :: t') (List.cons_ne_nil a t'))
    have hst_p : st.toFun v.fst = some v.snd := by
      cases t with
      | nil =>
        simp only [PartialDFA.evalFrom_nil, Option.some.injEq] at ht
        simpa [st, ht] using hr
      | cons a t' =>
        simp only [st, PartialDFA.TransitionSemigroup.mul_toFun, hr, Option.bind_some,
          PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList]
        exact ht
    let h := f * st * f
    have hph : h.toFun v.fst = some v.snd := by simp [h, hpf, hst_p, hqf]
    have hcomm : g * h = h * g := localSubsemigroup_comm hlt hf_idem w st
    have hqh : h.toFun v.snd = some v.snd := by
      have h1 := congrArg (fun x => x.toFun v.fst) hcomm
      simpa [hpg, hph, hqg] using h1
    have hq_st : (st * f).toFun v.snd = some v.snd := by
      simpa [h, hqf] using hqh
    cases t with
    | nil =>
      cases hsq : s.toFun v.snd with
      | none => simp [st, hsq] at hq_st
      | some r' =>
        simp only [st, PartialDFA.TransitionSemigroup.mul_toFun, hsq, Option.bind_some] at hq_st
        exact ⟨r', v.snd, rfl, rfl, A.reaches_of_action hq_st⟩
    | cons a t' =>
      cases hsq : s.toFun v.snd with
      | none => simp [st, hsq] at hq_st
      | some r' =>
        have hq_st' : (s * (PartialDFA.TransitionSemigroup.ofWord A
            (freeWordOfList (a :: t') (List.cons_ne_nil a t')) * f)).toFun v.snd = some v.snd := by
          simpa [st, mul_assoc] using hq_st
        rw [PartialDFA.TransitionSemigroup.mul_toFun, hsq, Option.bind_some] at hq_st'
        exact ⟨r', v.snd, rfl, rfl, A.reaches_of_action hq_st'⟩
  · rintro ⟨r, _, hr, hqeq, ht⟩
    cases hqeq
    rcases (A.reaches_iff).mp ht with ⟨t, ht⟩
    let st : PartialDFA.TransitionSemigroup A :=
      match t with
      | [] => s
      | a :: t' => s * PartialDFA.TransitionSemigroup.ofWord A
          (freeWordOfList (a :: t') (List.cons_ne_nil a t'))
    have hst_q : st.toFun v.snd = some v.snd := by
      cases t with
      | nil =>
        simp only [PartialDFA.evalFrom_nil, Option.some.injEq] at ht
        simpa [st, ht] using hr
      | cons a t' =>
        simp only [st, PartialDFA.TransitionSemigroup.mul_toFun, hr, Option.bind_some,
          PartialDFA.TransitionSemigroup.ofWord_toFun, freeWordToList_ofList]
        exact ht
    let h := f * st * f
    have hqh : h.toFun v.snd = some v.snd := by simp [h, hqf, hst_q]
    have hcomm : h * g = g * h := localSubsemigroup_comm hlt hf_idem st w
    have hp_hg : (h * g).toFun v.fst = some v.snd := by
      rw [hcomm]; simp [hpg, hqh]
    have hp_stfg : (st * (f * g)).toFun v.fst = some v.snd := by
      simpa [h, hpf, mul_assoc] using hp_hg
    cases t with
    | nil =>
      cases hsp : s.toFun v.fst with
      | none => simp [st, hsp] at hp_stfg
      | some r' =>
        have hp' : (f * g).toFun r' = some v.snd := by
          simpa [st, PartialDFA.TransitionSemigroup.mul_toFun, hsp] using hp_stfg
        exact ⟨r', v.snd, rfl, rfl, A.reaches_of_action hp'⟩
    | cons a t' =>
      cases hsp : s.toFun v.fst with
      | none => simp [st, hsp] at hp_stfg
      | some r' =>
        have hp' : (PartialDFA.TransitionSemigroup.ofWord A
            (freeWordOfList (a :: t') (List.cons_ne_nil a t')) * (f * g)).toFun r' =
            some v.snd := by
          have hp_assoc : (s * (PartialDFA.TransitionSemigroup.ofWord A
              (freeWordOfList (a :: t') (List.cons_ne_nil a t')) * (f * g))).toFun v.fst =
              some v.snd := by
            simpa [st, mul_assoc] using hp_stfg
          simpa [PartialDFA.TransitionSemigroup.mul_toFun, hsp] using hp_assoc
        exact ⟨r', v.snd, rfl, rfl, A.reaches_of_action hp'⟩

/-- Predicate packaging the two KMM conditions (Lemmas 3.1 and 3.1a) on an automaton `A`. -/
def SatisfiesKMM {α : Type u} {Q : Type v} (A : PartialDFA α Q) : Prop :=
  (∀ {p q : Q}, A.SameSCC p q → ∀ hsr : A.StrictlyReaches p q, ¬ A.InTwoTupleSCC ⟨p, q, hsr⟩) ∧
  (∀ {v : PartialDFA.TwoTupleNode A}, A.InTwoTupleSCC v →
    ∀ s : PartialDFA.TransitionSemigroup A,
      A.OptReaches (s.toFun v.fst) (some v.snd) ↔ A.OptReaches (s.toFun v.snd) (some v.snd))

theorem satisfiesKMM_iff {α : Type u} {Q : Type v} {A : PartialDFA α Q} :
    SatisfiesKMM A ↔
      (∀ {p q : Q}, A.SameSCC p q → ∀ hsr : A.StrictlyReaches p q, ¬ A.InTwoTupleSCC ⟨p, q, hsr⟩) ∧
      (∀ {v : PartialDFA.TwoTupleNode A}, A.InTwoTupleSCC v →
        ∀ s : PartialDFA.TransitionSemigroup A,
          A.OptReaches (s.toFun v.fst) (some v.snd) ↔
            A.OptReaches (s.toFun v.snd) (some v.snd)) := by
  rfl

/-- Necessity direction of KMM (`[K89]`, `[K91]`): every finite locally testable automaton
satisfies both Lemma 3.1 and Lemma 3.1a. -/
theorem satisfiesKMM_of_isLocallyTestable {α : Type u} {Q : Type v} [Finite Q]
    {A : PartialDFA α Q} (hlt : IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A)) :
    SatisfiesKMM A :=
  ⟨fun hscc hsr => lemma_3_1 hlt hscc hsr, fun hscc s => lemma_3_1a hlt hscc s⟩

end Papers.arxiv_2011_06253
