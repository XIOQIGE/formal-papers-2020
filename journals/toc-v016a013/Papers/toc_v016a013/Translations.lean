module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.Models
public import Papers.toc_v016a013.ProofSystems
public import Papers.toc_v016a013.TriangleLifting
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translating between mKW and CNF search problems (Section 8 and Corollary 3.4)

This module formalizes Section 8 and Corollary 3.4 of *Monotone Circuit Lower Bounds from
Resolution*:

* **Certificates and certificate complexity** (`IsCertificate`, `certComplexity`, `certSearch`,
  `certComplexity_cnfSearch_le`, `exists_cnf_of_certComplexity`, `paper.md:499-503`).
* **Binary gadget encoding** (`exists_binary_lifted_cnf`, `paper.md:505`): lifting a `k`-CNF to a
  `k * (⌈log₂ m⌉ + 1)`-CNF on `n * (⌈log₂ m⌉ + m)` variables.
* **Unary + binary-search total extension `S_tot`** (`unaryLiftedCNF`, `unaryLiftedCNF_unsat`,
  `unaryLiftedCNF_width_le`, `triDAG_composeInd_le_unaryLifted`, `paper.md:507-512`): lifting any
  unsatisfiable `k`-CNF `F` (`k ≥ 2`) to an unsatisfiable `2k`-CNF `F'` on `3 m n` variables such
  that `tri-DAG(S_F ∘ IND_m^n) ≤ tri-DAG(S_{F'}')`, with explicit `x'` binary-search witness
  clauses also reused in Corollary 3.5.
* **Corollary 3.4** (`corollary_3_4`, `paper.md:140`): for every unsatisfiable `k`-CNF `F` on `n`
  variables (`n ≥ 32768`), there exists an unsatisfiable `2k`-CNF `F'` on `≤ 3 * n ^ 721` variables
  such that every Cutting Planes refutation of `F'` has length at least `n ^ (w(S_F) / 4)`.
* **Nondeterministic rectangle covers → mKW search problems** (`MonoRectCover`,
  `exists_mKW_reduction_of_cover`, `exists_mKW_of_composeInd_cnf`, `paper.md:513-516`).
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Communication Cslib.Communication.Lifting Cslib.Logic.PL

/-! ### Certificates and CNF equivalence (`paper.md:499-503`) -/

/-- A partial assignment `ρ` is a certificate for `(x, o) ∈ S` if `x ∈ C_ρ⁻¹(1) ⊆ S⁻¹(o)`
(`paper.md:499`). -/
@[expose] def IsCertificate {n : ℕ} {O : Type*} (S : SearchProblem (Fin n → Bool) O)
    (ρ : PartialAssign n) (o : O) : Prop :=
  ρ.subcube ⊆ {z | S z o}

/-- A partial assignment `ρ` certifies input `x` in `S` if `x ∈ C_ρ⁻¹(1)` and `ρ` is a
certificate for `(x, o)` for some `o` (`paper.md:499`). -/
@[expose] def IsCertFor {n : ℕ} {O : Type*} (S : SearchProblem (Fin n → Bool) O)
    (x : Fin n → Bool) (ρ : PartialAssign n) : Prop :=
  x ∈ ρ.subcube ∧ ∃ o : O, IsCertificate S ρ o

/-- The certification search problem `S_cert`: on input `x`, return a certificate for `x` in `S`
(`paper.md:501`). -/
@[expose] def certSearch {n : ℕ} {O : Type*} (S : SearchProblem (Fin n → Bool) O) :
    SearchProblem (Fin n → Bool) (PartialAssign n) :=
  fun x ρ => IsCertFor S x ρ

/-- Certificate complexity of `S`: least `k` such that every `x ∈ {0, 1}^n` has a certificate of
width at most `k` (`paper.md:499`). -/
noncomputable def certComplexity {n : ℕ} {O : Type*} (S : SearchProblem (Fin n → Bool) O) : ℕ :=
  sInf {k | ∀ x : Fin n → Bool, ∃ ρ : PartialAssign n, ρ.width ≤ k ∧ IsCertFor S x ρ}

private theorem clause_eval_eq_false_iff {V : Type*} (z : V → Bool) (c : Clause V) :
    c.eval z = false ↔ ∀ l ∈ c, z l.1 = !l.2 := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  push Not
  refine forall₂_congr fun l _ => ?_
  cases z l.1 <;> cases l.2 <;> decide

/-- Every `k`-CNF contradiction `F` has `certComplexity (cnfSearch F) ≤ k` (`paper.md:503`). -/
theorem certComplexity_cnfSearch_le {n k : ℕ} {F : CNF (Fin n)} (hF : ¬ F.Satisfiable)
    (hk : ∀ c ∈ F, c.width ≤ k) :
    certComplexity (cnfSearch F) ≤ k := by
  classical
  refine Nat.sInf_le fun x => ?_
  obtain ⟨c, hcF, hcx⟩ := isTotal_cnfSearch hF x
  have hmem : {z : Fin n → Bool | c.eval z = false} ∈ ConjunctionsOfWidth n k := by
    let negc : List (Literal (Fin n)) := c.map fun l => (l.1, !l.2)
    have hset : conjunctionSet negc = {z | c.eval z = false} := by
      ext z
      simp only [mem_conjunctionSet_iff, negc, Set.mem_ofPred_eq, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, clause_eval_eq_false_iff, Literal.eval_eq_true_iff]
    have hwid : conjunctionLitWidth negc ≤ k := by
      have hsub : negc.toFinset = c.toFinset.image (fun l => (l.1, !l.2)) := by ext l; simp [negc]
      exact (hsub ▸ card_image_le).trans (hk c hcF)
    exact hset ▸ conjunctionSet_mem_conjunctionsOfWidth negc hwid
  rcases hmem with hemp | ⟨ρ, hρw, hρeq⟩
  · exfalso
    have hxmem : x ∈ ({z : Fin n → Bool | c.eval z = false} : Set _) := hcx
    rw [hemp] at hxmem; exact hxmem
  · refine ⟨ρ, hρw, ?_, c, fun z hz => ⟨hcF, ?_⟩⟩
    · rw [← hρeq]; exact hcx
    · rw [← hρeq] at hz; exact hz

/-- Conversely (`paper.md:503`): for any total search problem `S` of certificate complexity `≤ k`,
there exists an unsatisfiable `k`-CNF `F` whose CNF search problem `cnfSearch F` reduces directly
to `S` via an output map `ψ : Clause (Fin n) → O`. -/
theorem exists_cnf_of_certComplexity {n k : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O} (hS : IsTotal S)
    (hk : certComplexity S ≤ k) :
    ∃ (F : CNF (Fin n)) (ψ : Clause (Fin n) → O),
      ¬ F.Satisfiable ∧ (∀ c ∈ F, c.width ≤ k) ∧
      ∀ z c, cnfSearch F z c → S z (ψ c) := by
  classical
  have hne : {w | ∀ x : Fin n →
    Bool, ∃ ρ : PartialAssign n, ρ.width ≤ w ∧ IsCertFor S x ρ}.Nonempty := by
    refine ⟨n, fun x => ?_⟩
    obtain ⟨o, ho⟩ := hS x
    let ρ : PartialAssign n := fun i => some (x i)
    refine ⟨ρ, ρ.width_le, fun i b h => by simpa [ρ] using h, o, fun z hz => ?_⟩
    have hzx : z = x := funext fun i => hz i (x i) rfl
    rwa [hzx]
  have hspec := Nat.sInf_mem hne
  have hex : ∀ x : Fin n → Bool, ∃ ρ : PartialAssign n, ρ.width ≤ k ∧ IsCertFor S x ρ := by
    intro x
    obtain ⟨ρ, hρw, hcert⟩ := hspec x
    exact ⟨ρ, hρw.trans hk, hcert⟩
  let cert (x : Fin n → Bool) : PartialAssign n := (hex x).choose
  let F : CNF (Fin n) := (univ : Finset (Fin n → Bool)).toList.map fun x =>
    clauseOfPartialAssign (cert x)
  obtain ⟨o₀⟩ : Nonempty O := let ⟨o, _⟩ := hS (fun _ => false); ⟨o⟩
  let ψ (c : Clause (Fin n)) : O :=
    if h : ∃ x : Fin n → Bool, clauseOfPartialAssign (cert x) = c then
      (hex h.choose).choose_spec.2.2.choose
    else o₀
  refine ⟨F, ψ, ?_, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hcz : clauseOfPartialAssign (cert z) ∈ F :=
      List.mem_map.mpr ⟨z, mem_toList.mpr (mem_univ z), rfl⟩
    have htrue := (CNF.eval_eq_true_iff z F).mp hz _ hcz
    have hfalse := (eval_clauseOfPartialAssign_eq_false_iff (cert z) z).mpr
      (hex z).choose_spec.2.1
    rw [htrue] at hfalse; cases hfalse
  · intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact (width_clauseOfPartialAssign (cert x)).trans (hex x).choose_spec.1
  · intro z c ⟨hcF, hcz⟩
    have hex_c : ∃ x : Fin n → Bool, clauseOfPartialAssign (cert x) = c := by
      obtain ⟨x, _, hxc⟩ := List.mem_map.mp hcF
      exact ⟨x, hxc⟩
    simp only [ψ, hex_c, ↓reduceDIte]
    have hx_eq : clauseOfPartialAssign (cert hex_c.choose) = c := hex_c.choose_spec
    have hzsub : z ∈ (cert hex_c.choose).subcube :=
      (eval_clauseOfPartialAssign_eq_false_iff (cert hex_c.choose) z).mp (hx_eq.symm ▸ hcz)
    exact (hex hex_c.choose).choose_spec.2.2.choose_spec hzsub

/-! ### Unary + `x'` binary-search total lifted CNF `F'` (`paper.md:507-512`) -/

/-- Variable type for the unary + `x'` binary-search lifted CNF (`3 * m * n` variables):
Alice holds `x` (`Fin n × Fin m`) and `x'` (`Fin n × Fin m`), Bob holds `y` (`Fin n × Fin m`). -/
abbrev LiftedVar (n m : ℕ) := (Fin n × Fin m ⊕ Fin n × Fin m) ⊕ (Fin n × Fin m)

/-- There are `3 * m * n` lifted variables in `LiftedVar n m`. -/
theorem card_liftedVar (n m : ℕ) : Fintype.card (LiftedVar n m) = 3 * m * n := by
  simp only [LiftedVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Extended `x'` boundary convention (`paper.md:509`): `x'_{i, 0} = false`, `x'_{i, m} = true`,
and `x'_{i, t} = x' i t` for `0 < t < m`. -/
@[expose] def xPrimeExt {n m : ℕ} (x' : Fin n → Fin m → Bool) (i : Fin n) (t : Fin (m + 1)) :
    Bool :=
  if t.val = 0 then false
  else if hm : t.val < m then x' i ⟨t.val, hm⟩
  else true

/-- Every Boolean string with `0` at index `0` and `1` at index `m` contains a `01` transition
at some index `j : Fin m` (`paper.md:509-510`). -/
theorem exists_zero_one_transition {m : ℕ} (f : Fin (m + 1) → Bool)
    (h0 : f 0 = false) (h1 : f (Fin.last m) = true) :
    ∃ j : Fin m, f j.castSucc = false ∧ f j.succ = true := by
  have hex : ∃ t : ℕ, ∃ ht : t < m + 1, f ⟨t, ht⟩ = true := ⟨m, Nat.lt_succ_self m, h1⟩
  let t₀ := Nat.find hex
  obtain ⟨ht₀, hft₀⟩ := Nat.find_spec hex
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have hz : t₀ = 0 := by omega
    have h0eq : (⟨t₀, ht₀⟩ : Fin (m + 1)) = 0 := Fin.ext hz
    have hft : f 0 = true := h0eq ▸ hft₀
    rw [h0] at hft; cases hft
  refine ⟨⟨t₀ - 1, by omega⟩, ?_, ?_⟩
  · have hlt : t₀ - 1 < t₀ := by omega
    cases hf : f (⟨t₀ - 1, by omega⟩ : Fin m).castSucc
    · rfl
    · exact absurd (Nat.find_min hex hlt) (by push Not; exact ⟨by omega, hf⟩)
  · have heq : (⟨t₀ - 1, by omega⟩ : Fin m).succ = ⟨t₀, ht₀⟩ := Fin.ext (by simp; omega)
    rw [heq]; exact hft₀

/-- Goodness clause for coordinate `i : Fin n` and position `j : Fin m` (`paper.md:509-510`),
forbidding `(x'_ext i j = false ∧ x'_ext i (j+1) = true ∧ x_{i, j} = false)`.
Every goodness clause has width at most `3`. -/
@[expose] def goodClause {n m : ℕ} (i : Fin n) (j : Fin m) : Clause (LiftedVar n m) :=
  (if j.val = 0 then [] else [(.inl (.inr (i, j)), true)]) ++
  (if h : j.val + 1 < m then [(.inl (.inr (i, ⟨j.val + 1, h⟩)), false)] else []) ++
  [(.inl (.inl (i, j)), true)]

/-- Exact length of `goodClause i j`. -/
theorem goodClause_length {n m : ℕ} (i : Fin n) (j : Fin m) :
    (goodClause i j).length =
      (if j.val = 0 then 0 else 1) + (if j.val + 1 < m then 1 else 0) + 1 := by
  simp only [goodClause, List.length_append, List.length_singleton]
  split_ifs <;> simp

/-- Explicit literal list of `goodClause i j` at the left boundary `j = 0` when `1 < m`. -/
theorem goodClause_zero_lt {n m : ℕ} (i : Fin n) (j : Fin m) (hj0 : j.val = 0)
    (hjm : j.val + 1 < m) :
    goodClause i j =
      [(.inl (.inr (i, ⟨j.val + 1, hjm⟩)), false), (.inl (.inl (i, j)), true)] := by
  have h1 : 1 < m := by omega
  simp [goodClause, hj0, h1]

/-- Explicit literal list of `goodClause i j` at `j = 0` when `m = 1`. -/
theorem goodClause_zero_ge {n m : ℕ} (i : Fin n) (j : Fin m) (hj0 : j.val = 0)
    (hjm : ¬ j.val + 1 < m) :
    goodClause i j = [(.inl (.inl (i, j)), true)] := by
  have h1 : ¬ 1 < m := by omega
  simp [goodClause, hj0, h1]

/-- Explicit literal list of `goodClause i j` at an interior index `0 < j` and `j + 1 < m`. -/
theorem goodClause_pos_lt {n m : ℕ} (i : Fin n) (j : Fin m) (hj0 : j.val ≠ 0)
    (hjm : j.val + 1 < m) :
    goodClause i j =
      [(.inl (.inr (i, j)), true), (.inl (.inr (i, ⟨j.val + 1, hjm⟩)), false),
        (.inl (.inl (i, j)), true)] := by
  simp [goodClause, hj0, hjm]

/-- Explicit literal list of `goodClause i j` at the right boundary `0 < j` and `j + 1 = m`. -/
theorem goodClause_pos_ge {n m : ℕ} (i : Fin n) (j : Fin m) (hj0 : j.val ≠ 0)
    (hjm : ¬ j.val + 1 < m) :
    goodClause i j = [(.inl (.inr (i, j)), true), (.inl (.inl (i, j)), true)] := by
  simp [goodClause, hj0, hjm]

theorem width_goodClause_le {n m : ℕ} (i : Fin n) (j : Fin m) :
    (goodClause i j).width ≤ 3 := by
  have hlen : (goodClause i j).length ≤ 3 := by
    simp only [goodClause, List.length_append, List.length_singleton]
    split_ifs <;> simp
  exact (List.toFinset_card_le _).trans hlen

theorem eval_goodClause_eq_true_iff {n m : ℕ} (i : Fin n) (j : Fin m)
    (σ : LiftedVar n m → Bool) :
    (goodClause i j).eval σ = true ↔
      (xPrimeExt (fun a b => σ (.inl (.inr (a, b)))) i j.castSucc = false →
        xPrimeExt (fun a b => σ (.inl (.inr (a, b)))) i j.succ = true →
        σ (.inl (.inl (i, j))) = true) := by
  rcases j with ⟨jv, hjv⟩
  rw [Clause.eval_eq_true_iff]
  simp only [goodClause, List.mem_append, List.mem_singleton, xPrimeExt, Fin.val_castSucc,
    Fin.val_succ]
  cases jv with
  | zero =>
    by_cases hjm : 1 < m
    · simp only [↓reduceIte, zero_add, hjm, ↓reduceDIte, List.not_mem_nil, false_or,
        List.mem_singleton, one_ne_zero]
      cases h1 : σ (.inl (.inr (i, ⟨1, hjm⟩))) <;>
        cases h2 : σ (.inl (.inl (i, ⟨0, hjv⟩))) <;> simp [h1, h2]
    · simp only [↓reduceIte, zero_add, hjm, ↓reduceDIte, List.not_mem_nil, false_or,
        one_ne_zero, exists_eq_left]
      cases σ (.inl (.inl (i, ⟨0, hjv⟩))) <;> simp
  | succ k =>
    by_cases hjm : k + 1 + 1 < m
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hjv, hjm, ↓reduceDIte,
        List.mem_singleton]
      cases h0 : σ (.inl (.inr (i, ⟨k + 1, hjv⟩))) <;>
        cases h1 : σ (.inl (.inr (i, ⟨k + 1 + 1, hjm⟩))) <;>
        cases h2 : σ (.inl (.inl (i, ⟨k + 1, hjv⟩))) <;> simp [h0, h1, h2]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hjv, hjm, ↓reduceDIte,
        List.not_mem_nil, or_false, List.mem_singleton]
      cases h0 : σ (.inl (.inr (i, ⟨k + 1, hjv⟩))) <;>
        cases h2 : σ (.inl (.inl (i, ⟨k + 1, hjv⟩))) <;> simp [h0, h2]

/-- All `m * n` goodness clauses over `LiftedVar n m`. -/
@[expose] def allGoodClauses (n m : ℕ) : CNF (LiftedVar n m) :=
  (List.finRange n).flatMap fun i => (List.finRange m).map fun j => goodClause i j

/-- There are `n * m` goodness clauses in `allGoodClauses n m`. -/
theorem allGoodClauses_length (n m : ℕ) : (allGoodClauses n m).length = n * m := by
  simp [allGoodClauses, List.length_flatMap]

/-- Every goodness clause `goodClause i j` belongs to `allGoodClauses n m`. -/
theorem goodClause_mem_allGoodClauses {n m : ℕ} (i : Fin n) (j : Fin m) :
    goodClause i j ∈ allGoodClauses n m :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

/-- Lift a deduplicated clause `c` along a tuple of pointers `p : Fin c.length → Fin m`:
for each literal `(v, b) = c[t]`, emit `(x_{v, p t}, false)` and `(y_{v, p t}, b)`
(`paper.md:507`). -/
@[expose] def liftClause {n m : ℕ} (c : Clause (Fin n)) (p : Fin c.length → Fin m) :
    Clause (LiftedVar n m) :=
  (List.finRange c.length).flatMap fun t =>
    let l := c.get t
    [(.inl (.inl (l.1, p t)), false), (.inr (l.1, p t), l.2)]

/-- A lifted clause `liftClause c p` has length `2 * c.length`. -/
theorem liftClause_length {n m : ℕ} (c : Clause (Fin n)) (p : Fin c.length → Fin m) :
    (liftClause c p).length = 2 * c.length := by
  simp only [liftClause, List.length_flatMap, List.length_cons, List.length_nil]
  have hsum : ((List.finRange c.length).map fun _ => 2).sum = 2 * c.length := by
    simp [mul_comm]
  simpa using hsum

/-- Folding a multiplicative map over the literals of `liftClause c p` factors as a product over
the literal indices of `c`. -/
theorem liftClause_map_prod {n m : ℕ} {α : Type*} [CommMonoid α]
    (f : Literal (LiftedVar n m) → α) (c : Clause (Fin n)) (p : Fin c.length → Fin m) :
    ((liftClause c p).map f).prod =
      ∏ t : Fin c.length,
        f (.inl (.inl ((c.get t).1, p t)), false) *
          f (.inr ((c.get t).1, p t), (c.get t).2) := by
  have hflat : ∀ (ts : List (Fin c.length)),
      ((ts.flatMap fun t =>
          [(.inl (.inl ((c.get t).1, p t)), false),
            (.inr ((c.get t).1, p t), (c.get t).2)]).map f).prod =
        (ts.map fun t =>
          f (.inl (.inl ((c.get t).1, p t)), false) *
            f (.inr ((c.get t).1, p t), (c.get t).2)).prod := by
    intro ts
    induction ts with
    | nil => simp
    | cons t tl ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.prod_cons, ih, mul_assoc]
  have hlist_prod : ∀ {k : ℕ} (g : Fin k → α),
      ((List.finRange k).map g).prod = ∏ t : Fin k, g t := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ, List.map_map]
      exact congrArg (g 0 * ·) (ih fun t => g t.succ)
  rw [liftClause, hflat]
  exact hlist_prod _

theorem width_liftClause_le {n m : ℕ} (c : Clause (Fin n)) (p : Fin c.length → Fin m) :
    (liftClause c p).width ≤ 2 * c.length :=
  (List.toFinset_card_le _).trans (liftClause_length c p).le

/-- All pointer-instantiations of a single clause `c` (deduplicated first so
`c.dedup.length = c.width`). -/
@[expose] noncomputable def liftClausesOf {n m : ℕ} (c : Clause (Fin n)) : CNF (LiftedVar n m) := by
  classical
  let d := c.dedup
  exact ((univ : Finset (Fin d.length → Fin m)).toList).map fun p => liftClause d p

/-- Number of lifted clauses generated from `c`. -/
theorem liftClausesOf_length {n m : ℕ} (c : Clause (Fin n)) :
    (liftClausesOf (m := m) c).length = m ^ c.dedup.length := by
  classical
  simp [liftClausesOf]

/-- If `c` is duplicate-free (`c.Nodup`), every `liftClause c p` belongs to `liftClausesOf c`. -/
theorem liftClause_mem_liftClausesOf {n m : ℕ} {c : Clause (Fin n)} (hnd : c.Nodup)
    (p : Fin c.length → Fin m) :
    liftClause c p ∈ liftClausesOf (m := m) c := by
  classical
  unfold liftClausesOf
  dsimp only
  generalize hd : c.dedup = d
  have hdc : d = c := hd ▸ hnd.dedup
  subst hdc
  exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (mem_univ p), rfl⟩

/-- The full unary + `x'` binary-search lifted CNF `F'` (`paper.md:507-512`) over `LiftedVar n m`
(`3 * m * n` variables). -/
@[expose] noncomputable def unaryLiftedCNF {n : ℕ} (m : ℕ) (F : CNF (Fin n)) :
    CNF (LiftedVar n m) :=
  allGoodClauses n m ++ F.flatMap (liftClausesOf (m := m))

/-- Total clause count of `unaryLiftedCNF m F`. -/
theorem unaryLiftedCNF_length {n : ℕ} (m : ℕ) (F : CNF (Fin n)) :
    (unaryLiftedCNF m F).length = n * m + (F.flatMap (liftClausesOf (m := m))).length := by
  rw [unaryLiftedCNF, List.length_append, allGoodClauses_length]

/-- Every goodness clause belongs to `unaryLiftedCNF m F`. -/
theorem goodClause_mem_unaryLiftedCNF {n : ℕ} (m : ℕ) (F : CNF (Fin n))
    (i : Fin n) (j : Fin m) :
    goodClause i j ∈ unaryLiftedCNF m F :=
  List.mem_append_left _ (goodClause_mem_allGoodClauses i j)

/-- Every lifted clause of a clause `c ∈ F` belongs to `unaryLiftedCNF m F`. -/
theorem mem_unaryLiftedCNF_of_mem_liftClausesOf {n m : ℕ} {F : CNF (Fin n)}
    {c : Clause (Fin n)} (hc : c ∈ F) {D : Clause (LiftedVar n m)}
    (hD : D ∈ liftClausesOf (m := m) c) :
    D ∈ unaryLiftedCNF m F :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hD⟩)

/-- Every clause of `unaryLiftedCNF m F` has width at most `max (2 * k) 3` when `F` is a `k`-CNF. -/
theorem unaryLiftedCNF_width_le {n m k : ℕ} {F : CNF (Fin n)} (hk : ∀ c ∈ F, c.width ≤ k) :
    ∀ D ∈ unaryLiftedCNF m F, D.width ≤ max (2 * k) 3 := by
  classical
  intro D hD
  simp only [unaryLiftedCNF, List.mem_append] at hD
  rcases hD with hgood | hlifted
  · simp only [allGoodClauses, List.mem_flatMap, List.mem_map] at hgood
    obtain ⟨i, _, j, _, rfl⟩ := hgood
    exact (width_goodClause_le i j).trans (le_max_right _ _)
  · simp only [List.mem_flatMap] at hlifted
    obtain ⟨c, hcF, hDc⟩ := hlifted
    simp only [liftClausesOf, List.mem_map] at hDc
    obtain ⟨p, _, rfl⟩ := hDc
    have hdlen : c.dedup.length = c.width := by
      rw [Clause.width, ← List.toFinset_card_of_nodup (List.nodup_dedup c), List.toFinset_dedup]
    have h1 := width_liftClause_le c.dedup p
    rw [hdlen] at h1
    exact (h1.trans (Nat.mul_le_mul_left 2 (hk c hcF))).trans (le_max_left _ _)

/-- If `F` is unsatisfiable and `1 ≤ m`, then `unaryLiftedCNF m F` is unsatisfiable. -/
theorem unaryLiftedCNF_unsat {n m : ℕ} (hm : 1 ≤ m) {F : CNF (Fin n)} (hF : ¬ F.Satisfiable) :
    ¬ (unaryLiftedCNF m F).Satisfiable := by
  classical
  rintro ⟨σ, hσ⟩
  have hsat := (CNF.eval_eq_true_iff σ (unaryLiftedCNF m F)).mp hσ
  -- Step 1: every goodness clause holds, so every `i : Fin n` has a `01`-transition `p i` with
  -- `σ (.inl (.inl (i, p i))) = true`.
  have hex_p (i : Fin n) : ∃ j : Fin m, σ (.inl (.inl (i, j))) = true := by
    let f : Fin (m + 1) → Bool := xPrimeExt (fun a b => σ (.inl (.inr (a, b)))) i
    have h0 : f 0 = false := by simp [f, xPrimeExt]
    have h1 : f (Fin.last m) = true := by
      have hne : m ≠ 0 := by omega
      simp [f, xPrimeExt, hne]
    obtain ⟨j, hj0, hj1⟩ := exists_zero_one_transition f h0 h1
    have hgood_mem : goodClause i j ∈ unaryLiftedCNF m F :=
      List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
    have hgood_true := (eval_goodClause_eq_true_iff i j σ).mp (hsat _ hgood_mem)
    exact ⟨j, hgood_true hj0 hj1⟩
  let p : Fin n → Fin m := fun i => (hex_p i).choose
  have hp_true (i : Fin n) : σ (.inl (.inl (i, p i))) = true := (hex_p i).choose_spec
  -- Step 2: evaluate `F` on `z i := σ (.inr (i, p i))`.
  let z : Fin n → Bool := fun i => σ (.inr (i, p i))
  obtain ⟨c, hcF, hcz⟩ := isTotal_cnfSearch hF z
  let d := c.dedup
  let pt : Fin d.length → Fin m := fun t => p (d.get t).1
  have hD_mem : liftClause d pt ∈ unaryLiftedCNF m F := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hcF, ?_⟩)
    simp only [liftClausesOf, List.mem_map, mem_toList, mem_univ, true_and]
    exact ⟨pt, rfl⟩
  have hD_true := (Clause.eval_eq_true_iff σ (liftClause d pt)).mp (hsat _ hD_mem)
  obtain ⟨l, hl_mem, hl_true⟩ := hD_true
  simp only [liftClause, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
  obtain ⟨t, _, rfl | rfl⟩ := hl_mem
  · dsimp only [pt] at hl_true
    have := hp_true (d.get t).1
    rw [this] at hl_true; cases hl_true
  · dsimp only [pt] at hl_true
    have hmem_c : d.get t ∈ c := List.mem_dedup.mp (List.get_mem d t)
    have hfalse := (clause_eval_eq_false_iff z c).mp hcz (d.get t) hmem_c
    simp only [z] at hfalse
    rw [hl_true] at hfalse
    revert hfalse; cases (d.get t).2 <;> decide

/-- Alice's unary + `x'` encoding of `x : Fin n → Fin m` (`paper.md:510`). -/
@[expose] def aliceUnaryEncode {n m : ℕ} (x : Fin n → Fin m) :
    (Fin n × Fin m ⊕ Fin n × Fin m) → Bool
  | .inl (i, j) => decide (j = x i)
  | .inr (i, j) => decide ((x i).val < j.val)

/-- Any triangle-DAG solving the natural Alice/Bob bipartition of `unaryLiftedCNF m F` solves
`S_F ∘ IND_m^n` with the same size (`paper.md:510`). -/
theorem triDAG_composeInd_le_unaryLifted {n m : ℕ} (hm : 1 ≤ m) {F : CNF (Fin n)}
    (hF : ¬ F.Satisfiable)
    (e : Fin (2 * m * n) ⊕ Fin (m * n) ≃ Fin (3 * m * n))
    (evA : Fin (2 * m * n) ≃ (Fin n × Fin m ⊕ Fin n × Fin m))
    (evB : Fin (m * n) ≃ (Fin n × Fin m)) :
    let evAll : LiftedVar n m ≃ Fin (3 * m * n) := (Equiv.sumCongr evA.symm evB.symm).trans e
    triDAG (composeInd m (cnfSearch F)) ≤
      triDAG (bipartitionSearch e (cnfSearch ((unaryLiftedCNF m F).relabel evAll))) := by
  classical
  intro evAll
  let F' := (unaryLiftedCNF m F).relabel evAll
  have hF'_unsat : ¬ F'.Satisfiable := by
    rintro ⟨σ, hσ⟩
    exact unaryLiftedCNF_unsat hm hF ⟨σ ∘ evAll, by rwa [CNF.eval_relabel] at hσ⟩
  have hne : Nonempty (FDAG (Triangles (Fin (2 * m * n) → Bool) (Fin (m * n) → Bool))
      (bipartitionSearch e (cnfSearch F'))) := by
    have hrect := exists_rectDAG_of_isTotal_nonempty (isTotal_bipartitionSearch e
      (isTotal_cnfSearch hF'_unsat))
    exact ⟨hrect.some.monoFamily (rectangles_subset_triangles _ _)⟩
  obtain ⟨D, hDsize⟩ := exists_triDAG_eq hne
  rw [← hDsize]
  -- Define product reduction `φ (x, y) = (φA x, φB y)` and output map `ψ : Clause → Clause`.
  let φA (x : Fin n → Fin m) : Fin (2 * m * n) → Bool := fun a => aliceUnaryEncode x (evA a)
  let φB (y : Fin n → Fin m → Bool) : Fin (m * n) → Bool := fun b => y (evB b).1 (evB b).2
  obtain ⟨c₀, hc₀F, _⟩ := isTotal_cnfSearch hF (fun _ => false)
  let ψ (cl : Clause (Fin (3 * m * n))) : Clause (Fin n) :=
    if h : ∃ c ∈ F, ∃ D0 ∈ liftClausesOf (m := m) c, D0.relabel evAll = cl then h.choose else c₀
  have htri : ∀ T ∈ Triangles (Fin (2 * m * n) → Bool) (Fin (m * n) → Bool),
      (fun p : (Fin n → Fin m) × (Fin n → Fin m → Bool) => (φA p.1, φB p.2)) ⁻¹' T ∈
        Triangles (Fin n → Fin m) (Fin n → Fin m → Bool) := by
    rintro T ⟨a, b, rfl⟩
    exact ⟨fun x => a (φA x), fun y => b (φB y), rfl⟩
  have hred : ∀ p cl, bipartitionSearch e (cnfSearch F') (φA p.1, φB p.2) cl →
      composeInd m (cnfSearch F) p (ψ cl) := by
    rintro ⟨x, y⟩ cl ⟨hclF', hcl_false⟩
    -- Compute the underlying assignment `σ = bipartitionEquiv e (φA x, φB y) ∘ evAll`.
    let σ : LiftedVar n m → Bool := bipartitionEquiv e (φA x, φB y) ∘ evAll
    have hσ_x (i : Fin n) (j : Fin m) : σ (.inl (.inl (i, j))) = decide (j = x i) := by
      simp [σ, evAll, φA, aliceUnaryEncode]
    have hσ_x' (i : Fin n) (j : Fin m) : σ (.inl (.inr (i, j))) = decide ((x i).val < j.val) := by
      simp [σ, evAll, φA, aliceUnaryEncode]
    have hσ_y (i : Fin n) (j : Fin m) : σ (.inr (i, j)) = y i j := by
      simp [σ, evAll, φB]
    -- Every goodness clause is satisfied by `σ`.
    have hgood_sat (i : Fin n) (j : Fin m) : (goodClause i j).eval σ = true := by
      rw [eval_goodClause_eq_true_iff]
      intro h0 h1
      have hext (t : Fin (m + 1)) :
          xPrimeExt (fun a b => σ (.inl (.inr (a, b)))) i t = decide ((x i).val < t.val) := by
        simp only [xPrimeExt]
        split_ifs with ht0 htm
        · rw [ht0]; simp
        · exact hσ_x' i ⟨t.val, htm⟩
        · have hlt : (x i).val < t.val := lt_of_lt_of_le (x i).isLt (by omega)
          simp [hlt]
      rw [hext, Fin.val_castSucc, decide_eq_false_iff_not] at h0
      rw [hext, Fin.val_succ, decide_eq_true_eq] at h1
      have hjeq : j = x i := Fin.ext (by omega)
      simp [hσ_x, hjeq]
    -- Extract the original clause `D0 ∈ unaryLiftedCNF m F` with `D0.relabel evAll = cl`.
    obtain ⟨D0, hD0_mem, hD0_eq⟩ := List.mem_map.mp hclF'
    have hD0_false : D0.eval σ = false := by
      have : (D0.relabel evAll).eval (bipartitionEquiv e (φA x, φB y)) = false := by
        rwa [hD0_eq]
      rwa [Clause.eval_relabel] at this
    -- `D0` cannot be a goodness clause.
    have hD0_lifted : D0 ∈ F.flatMap (liftClausesOf (m := m)) := by
      rcases List.mem_append.mp hD0_mem with hgood | hlifted
      · simp only [allGoodClauses, List.mem_flatMap, List.mem_map] at hgood
        obtain ⟨i, _, j, _, rfl⟩ := hgood
        rw [hgood_sat i j] at hD0_false; cases hD0_false
      · exact hlifted
    obtain ⟨c, hcF, hDc⟩ := List.mem_flatMap.mp hD0_lifted
    have hex_c : ∃ c' ∈ F, ∃ D1 ∈ liftClausesOf (m := m) c', D1.relabel evAll = cl :=
      ⟨c, hcF, D0, hDc, hD0_eq⟩
    simp only [ψ, hex_c, ↓reduceDIte]
    obtain ⟨hc'F, D1, hD1, hD1_eq⟩ := hex_c.choose_spec
    have hD1_false : D1.eval σ = false := by
      have : (D1.relabel evAll).eval (bipartitionEquiv e (φA x, φB y)) = false := by
        rwa [hD1_eq]
      rwa [Clause.eval_relabel] at this
    simp only [liftClausesOf, List.mem_map] at hD1
    obtain ⟨pt, _, rfl⟩ := hD1
    refine ⟨hc'F, ?_⟩
    rw [clause_eval_eq_false_iff]
    intro l hl
    have hl_dedup : l ∈ hex_c.choose.dedup := List.mem_dedup.mpr hl
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp hl_dedup
    have hlit1 : (.inl (.inl ((hex_c.choose.dedup.get t).1, pt t)), false) ∈
        liftClause hex_c.choose.dedup pt := by
      simp only [liftClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨t, .inl rfl⟩
    have hlit2 : (.inr ((hex_c.choose.dedup.get t).1, pt t), (hex_c.choose.dedup.get t).2) ∈
        liftClause hex_c.choose.dedup pt := by
      simp only [liftClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨t, .inr rfl⟩
    have hf1 := (clause_eval_eq_false_iff σ _).mp hD1_false _ hlit1
    have hf2 := (clause_eval_eq_false_iff σ _).mp hD1_false _ hlit2
    dsimp only at hf1 hf2
    rw [hσ_x] at hf1
    have hpt_eq : pt t = x (hex_c.choose.dedup.get t).1 := by
      simpa using hf1
    rw [hσ_y, hpt_eq, ht] at hf2
    rw [ind_apply]
    exact hf2
  exact triDAG_le_of_dag (D.comap (fun p => (φA p.1, φB p.2)) ψ htri hred)

/-! ### Implication chain helper for `k = 1` and Corollary 3.4 -/

/-- The `(n + 1)`-clause unsatisfiable `2`-CNF implication chain on `n` variables:
`x_0, ¬x_0 ∨ x_1, ..., ¬x_{n-2} ∨ x_{n-1}, ¬x_{n-1}` (for `1 ≤ n`). Every clause is essential,
so any Cutting Planes refutation has length at least `n + 1`. -/
private def implChainCNF (n : ℕ) (hn : 1 ≤ n) : CNF (Fin n) :=
  [[(⟨0, hn⟩, true)], [(⟨n - 1, by omega⟩, false)]] ++
    (List.finRange (n - 1)).map fun i =>
      [(⟨i.val, by omega⟩, false), (⟨i.val + 1, by omega⟩, true)]

private theorem implChainCNF_width_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ c ∈ implChainCNF n hn, c.width ≤ 2 := by
  intro c hc
  simp only [implChainCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hc
  rcases hc with (rfl | rfl) | ⟨i, _, rfl⟩
  · exact (List.toFinset_card_le _).trans (by simp)
  · exact (List.toFinset_card_le _).trans (by simp)
  · exact (List.toFinset_card_le _).trans (by simp)

private theorem implChainCNF_unsat {n : ℕ} (hn : 1 ≤ n) : ¬ (implChainCNF n hn).Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hsat := (CNF.eval_eq_true_iff σ (implChainCNF n hn)).mp hσ
  have h0 : σ ⟨0, hn⟩ = true := by
    have := hsat [(⟨0, hn⟩, true)] (by simp [implChainCNF])
    simpa [Clause.eval_eq_true_iff, Literal.eval_eq_true_iff] using this
  have hstep : ∀ k (hk : k < n), σ ⟨k, hk⟩ = true := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hcl : [(⟨k, by omega⟩, false), (⟨k + 1, hk⟩, true)] ∈ implChainCNF n hn := by
        refine List.mem_append_right _ (List.mem_map.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩)
      have ht := (Clause.eval_eq_true_iff σ _).mp (hsat _ hcl)
      rcases ht with ⟨l, hl, hlt⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · dsimp only at hlt; rw [hprev] at hlt; cases hlt
      · exact hlt
  have hlast := hsat [(⟨n - 1, by omega⟩, false)] (by simp [implChainCNF])
  have hfalse : σ ⟨n - 1, by omega⟩ = false := by
    simpa [Clause.eval_eq_true_iff, Literal.eval_eq_true_iff] using hlast
  have htrue := hstep (n - 1) (by omega)
  rw [htrue] at hfalse; cases hfalse

private theorem implChainCNF_cp_length_ge {n s : ℕ} (hn : 1 ≤ n)
    (hcp : CuttingPlanes.RefutableInSize (implChainCNF n hn).toIneqs s) :
    n ≤ s := by
  classical
  obtain ⟨ls, hproof, hcontra, hlen⟩ := hcp
  have hrest := hproof.restrict
  -- For each `i : Fin (n - 1)`, the inequality of `[(i, false), (i+1, true)]` MUST appear in `ls`;
  -- otherwise the threshold assignment `σ_i(j) = decide (j ≤ i)` satisfies all hypotheses in `ls`!
  let cl (i : Fin (n - 1)) : Clause (Fin n) :=
    [(⟨i.val, by omega⟩, false), (⟨i.val + 1, by omega⟩, true)]
  have hmem_ls (i : Fin (n - 1)) : (cl i).toIneq ∈ ls := by
    by_contra hnot
    let σ : Fin n → Bool := fun j => decide (j.val ≤ i.val)
    have hholds : ∀ I ∈ (implChainCNF n hn).toIneqs ∩ {I | I ∈ ls}, I.Holds σ := by
      rintro I ⟨⟨c, hc, rfl⟩, hc_ls⟩
      rw [Clause.holds_toIneq_iff]
      simp only [implChainCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hc
      rcases hc with (rfl | rfl) | ⟨j, _, rfl⟩
      · simp [σ]
      · simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left,
          σ, decide_eq_false_iff_not, not_le]
        omega
      · by_cases hji : j = i
        · subst hji; exact absurd hc_ls hnot
        · rw [Clause.eval_eq_true_iff]
          by_cases hlt : j.val < i.val
          · refine ⟨(⟨j.val + 1, by omega⟩, true), by simp, ?_⟩
            simp only [σ, decide_eq_true_eq]; omega
          · refine ⟨(⟨j.val, by omega⟩, false), by simp, ?_⟩
            have hgt : i.val < j.val := by
              have : j.val ≠ i.val := fun e => hji (Fin.ext e)
              omega
            simp only [σ, decide_eq_false_iff_not, not_le]; omega
    exact Ineq.not_holds_contra σ (hrest.holds hholds hcontra)
  -- Also `[(0, true)].toIneq ∈ ls` (otherwise `σ ≡ false` satisfies all remaining clauses).
  have hmem0 : Clause.toIneq ([(⟨0, hn⟩, true)] : Clause (Fin n)) ∈ ls := by
    by_contra hnot
    let σ : Fin n → Bool := fun _ => false
    have hholds : ∀ I ∈ (implChainCNF n hn).toIneqs ∩ {I | I ∈ ls}, I.Holds σ := by
      rintro I ⟨⟨c, hc, rfl⟩, hc_ls⟩
      rw [Clause.holds_toIneq_iff]
      simp only [implChainCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hc
      rcases hc with (rfl | rfl) | ⟨j, _, rfl⟩
      · exact absurd hc_ls hnot
      · simp [σ]
      · exact (Clause.eval_eq_true_iff σ _).mpr ⟨_, List.mem_cons_self, by simp [σ]⟩
    exact Ineq.not_holds_contra σ (hrest.holds hholds hcontra)
  -- Map `Option (Fin (n - 1))` injectively into `ls.toFinset`.
  let tag : Option (Fin (n - 1)) → Ineq (Fin n)
    | none => Clause.toIneq ([(⟨0, hn⟩, true)] : Clause (Fin n))
    | some i => (cl i).toIneq
  have hinj : Function.Injective tag := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j =>
        have hc := congrArg (fun I => I.coeff ⟨j.val + 1, by omega⟩) hab
        have h1 : (tag none).coeff ⟨j.val + 1, by omega⟩ = 0 := by
          simp [tag, Clause.toIneq]
        have h2 : (tag (some j)).coeff ⟨j.val + 1, by omega⟩ = 1 := by
          have hne2 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
            intro e; have := congrArg Fin.val e; simp at this
          simp [tag, cl, Clause.toIneq, List.toFinset_cons, sum_insert, hne2.symm]
        rw [h1, h2] at hc; cases hc
    | some i =>
      cases b with
      | none =>
        have hc := congrArg (fun I => I.coeff ⟨i.val + 1, by omega⟩) hab
        have h1 : (tag none).coeff ⟨i.val + 1, by omega⟩ = 0 := by
          simp [tag, Clause.toIneq]
        have h2 : (tag (some i)).coeff ⟨i.val + 1, by omega⟩ = 1 := by
          have hne2 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
            intro e; have := congrArg Fin.val e; simp at this
          simp [tag, cl, Clause.toIneq, List.toFinset_cons, sum_insert, hne2.symm]
        rw [h1, h2] at hc; cases hc
      | some j =>
        congr 1
        by_contra hne
        have hc := congrArg (fun I => I.coeff ⟨i.val + 1, by omega⟩) hab
        have hval_ne : i.val ≠ j.val := fun e => hne (Fin.ext e)
        have h1 : (tag (some i)).coeff ⟨i.val + 1, by omega⟩ = 1 := by
          have hne2 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
            intro e; have := congrArg Fin.val e; simp at this
          simp [tag, cl, Clause.toIneq, List.toFinset_cons, sum_insert, hne2.symm]
        have h2 : (tag (some j)).coeff ⟨i.val + 1, by omega⟩ ≤ 0 := by
          have hne2 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
            intro e; have := congrArg Fin.val e; simp at this; omega
          have hne_lit : ((⟨j.val, by omega⟩, false) : Literal (Fin n)) ≠
              (⟨j.val + 1, by omega⟩, true) := by simp
          simp only [tag, cl, Clause.toIneq, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, sum_insert (notMem_singleton.mpr hne_lit), sum_singleton,
            Ineq.coeff_add, Ineq.coeff_contra, zero_add, Literal.toIneq_false,
            Literal.toIneq_true, Ineq.coeff_leOne, Ineq.coeff_nonneg, Finsupp.add_apply,
            Finsupp.single_apply, hne2, ↓reduceIte, add_zero]
          split_ifs <;> omega
        rw [h1] at hc; omega
  have hcard : Fintype.card (Option (Fin (n - 1))) ≤ ls.toFinset.card := by
    refine card_le_card_of_injOn tag (fun a _ => ?_) (fun _ _ _ _ h => hinj h)
    cases a with
    | none => exact List.mem_toFinset.mpr hmem0
    | some i => exact List.mem_toFinset.mpr (hmem_ls i)
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  have hle_len := List.toFinset_card_le ls
  omega

/-- **Corollary 3.4** (`paper.md:140`): for any unsatisfiable `k`-CNF `F` on `n` variables
(`n ≥ 32768`), there exists an unsatisfiable `2k`-CNF `F'` on `N ≤ 3 * n ^ 721` variables such
that every Cutting Planes refutation of `F'` has length at least `n ^ (w(S_F) / 4)`. -/
theorem corollary_3_4 {n k : ℕ} (hn : 32768 ≤ n) {F : CNF (Fin n)}
    (hF : ¬ F.Satisfiable) (hk : ∀ c ∈ F, c.width ≤ k) :
    ∃ (N : ℕ) (F' : CNF (Fin N)),
      N ≤ 3 * n ^ 721 ∧
      ¬ F'.Satisfiable ∧
      (∀ c ∈ F', c.width ≤ 2 * k) ∧
      ∀ s : ℕ, CuttingPlanes.RefutableInSize F'.toIneqs s →
        (n : ℝ) ^ ((conjWidth (cnfSearch F) : ℝ) / 4) ≤ (s : ℝ) := by
  classical
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · -- `k = 0`: `F` contains `[]`, so `w(S_F) = 0`; take `F' = [[]]`.
      have hnil : [] ∈ F := by
        obtain ⟨c, hcF, _⟩ := isTotal_cnfSearch hF (fun _ => false)
        exact Clause.eq_nil_of_width_eq_zero (Nat.eq_zero_of_le_zero (hk c hcF)) ▸ hcF
      have hw0 : conjWidth (cnfSearch F) = 0 := by
        refine Nat.eq_zero_of_le_zero (conjWidth_le_of_dag ?_)
        exact {
          size := 1
          root := ⟨0, Nat.zero_lt_one⟩
          feasible := fun _ => Set.univ
          mem_family := fun _ => .inr ⟨PartialAssign.empty n, by simp, by simp⟩
          root_eq := rfl
          kind := fun _ => .leaf []
          internal_subset := fun _ _ _ h => by cases h
          leaf_subset := fun _ o h z _ => by cases h; exact ⟨hnil, rfl⟩
        }
      refine ⟨1, [[]], ?_, ?_, ?_, ?_⟩
      · have : 1 ≤ n ^ 721 := one_le_pow₀ (by omega); omega
      · rintro ⟨σ, hσ⟩; simp at hσ
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; simp
      · intro s ⟨ls, _, hcontra, hlen⟩
        rw [hw0]; simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
        have hpos : 1 ≤ ls.length := List.length_pos_of_mem hcontra
        exact_mod_cast hpos.trans hlen
    · -- `k = 1`: `w(S_F) ≤ 1`, so `n ^ (w / 4) ≤ n`; take the `2`-CNF implication chain.
      have hw1 : conjWidth (cnfSearch F) ≤ 1 := by
        by_cases hnil : [] ∈ F
        · refine (conjWidth_le_of_dag ?_).trans (Nat.zero_le 1)
          exact {
            size := 1, root := ⟨0, Nat.zero_lt_one⟩, feasible := fun _ => Set.univ
            mem_family := fun _ => .inr ⟨PartialAssign.empty n, by simp, by simp⟩
            root_eq := rfl, kind := fun _ => .leaf []
            internal_subset := fun _ _ _ h => by cases h
            leaf_subset := fun _ o h z _ => by cases h; exact ⟨hnil, rfl⟩
          }
        · -- Since `F` is unsatisfiable and every clause has width `1`, there exists `v` with both
          -- `[(v, true)]` and `[(v, false)]` (up to duplicates) in `F`.
          have hex_opp : ∃ (v : Fin n) (c1 c2 : Clause (Fin n)),
              c1 ∈ F ∧ c2 ∈ F ∧ (∀ l ∈ c1, l = (v, true)) ∧ (∀ l ∈ c2, l = (v, false)) ∧
              c1 ≠ [] ∧ c2 ≠ [] := by
            by_contra hno
            push Not at hno
            -- Assign `σ v = true` iff some clause in `F` consists solely of `(v, true)`.
            let σ : Fin n → Bool := fun v =>
              decide (∃ c ∈ F, c ≠ [] ∧ ∀ l ∈ c, l = (v, true))
            apply hF
            refine ⟨σ, (CNF.eval_eq_true_iff σ F).mpr fun c hcF => ?_⟩
            have hcne : c ≠ [] := fun h => hnil (h ▸ hcF)
            obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil c hcne
            have hall : ∀ l ∈ c, l = l₀ := by
              intro l hl
              have hcard : c.toFinset.card ≤ 1 := hk c hcF
              have hsub : ({l, l₀} : Finset _) ⊆ c.toFinset := by
                intro a ha; simp only [mem_insert, mem_singleton] at ha
                rcases ha with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
              by_contra hneq
              have h2 : 2 ≤ c.toFinset.card := by
                have := card_le_card hsub
                rwa [card_pair hneq] at this
              omega
            rw [Clause.eval_eq_true_iff]
            refine ⟨l₀, hl₀, ?_⟩
            rcases l₀ with ⟨v, b⟩
            dsimp only
            cases b
            · simp only [σ, decide_eq_false_iff_not]
              rintro ⟨c1, hc1F, hc1ne, hc1all⟩
              exact hcne (hno v c1 c hc1F hcF hc1all hall hc1ne)
            · simp only [σ, decide_eq_true_eq]
              exact ⟨c, hcF, hcne, hall⟩
          obtain ⟨v, c1, c2, hc1F, hc2F, hc1all, hc2all, hc1ne, hc2ne⟩ := hex_opp
          have hwin : ExplorerWins (cnfSearch F) 1 (PartialAssign.empty n) := by
            refine ExplorerWins.query (by simp) v rfl (by
              exact (PartialAssign.width_set_some_le _ v false).trans (by simp)) ?_ ?_
            · refine ExplorerWins.leaf ((PartialAssign.width_set_some_le _ v false).trans (by simp))
                c1 fun z hz => ⟨hc1F, (clause_eval_eq_false_iff z c1).mpr fun l hl => ?_⟩
              rw [hc1all l hl]
              exact hz v false (PartialAssign.set_self _ v (some false))
            · refine ExplorerWins.leaf ((PartialAssign.width_set_some_le _ v true).trans (by simp))
                c2 fun z hz => ⟨hc2F, (clause_eval_eq_false_iff z c2).mpr fun l hl => ?_⟩
              rw [hc2all l hl]
              exact hz v true (PartialAssign.set_self _ v (some true))
          exact conjWidth_le_of_explorerWins hwin
      refine ⟨n, implChainCNF n (by omega), ?_, implChainCNF_unsat (by omega),
        implChainCNF_width_le (by omega), fun s hcp => ?_⟩
      · have : n ≤ n ^ 721 := le_self_pow₀ (by omega) (by omega); omega
      · have hns : n ≤ s := implChainCNF_cp_length_ge (by omega) hcp
        have hle1 : (conjWidth (cnfSearch F) : ℝ) / 4 ≤ 1 := by
          have : (conjWidth (cnfSearch F) : ℝ) ≤ 1 := by exact_mod_cast hw1
          linarith
        calc (n : ℝ) ^ ((conjWidth (cnfSearch F) : ℝ) / 4)
            ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hle1
          _ = (n : ℝ) := Real.rpow_one _
          _ ≤ (s : ℝ) := by exact_mod_cast hns
  · -- `k ≥ 2`: use `unaryLiftedCNF (n ^ 720) F` and Theorem 3.3!
    let m : ℕ := n ^ 720
    have hm1 : 1 ≤ m := one_le_pow₀ (by omega)
    have hcardA : Fintype.card (Fin (2 * m * n)) =
        Fintype.card (Fin n × Fin m ⊕ Fin n × Fin m) := by
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod]; ring
    have hcardB : Fintype.card (Fin (m * n)) = Fintype.card (Fin n × Fin m) := by
      simp only [Fintype.card_fin, Fintype.card_prod]; ring
    have hcardAll : Fintype.card (Fin (2 * m * n) ⊕ Fin (m * n)) =
      Fintype.card (Fin (3 * m * n)) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; ring
    let evA : Fin (2 * m * n) ≃ (Fin n × Fin m ⊕ Fin n × Fin m) := Fintype.equivOfCardEq hcardA
    let evB : Fin (m * n) ≃ (Fin n × Fin m) := Fintype.equivOfCardEq hcardB
    let e : Fin (2 * m * n) ⊕ Fin (m * n) ≃ Fin (3 * m * n) := Fintype.equivOfCardEq hcardAll
    let evAll : LiftedVar n m ≃ Fin (3 * m * n) := (Equiv.sumCongr evA.symm evB.symm).trans e
    let F' : CNF (Fin (3 * m * n)) := (unaryLiftedCNF m F).relabel evAll
    refine ⟨3 * m * n, F', ?_, ?_, ?_, ?_⟩
    · have : 3 * m * n = 3 * n ^ 721 := by
        rw [show (721 : ℕ) = 720 + 1 by rfl, pow_add, pow_one]; dsimp only [m]; ring
      omega
    · rintro ⟨σ, hσ⟩
      exact unaryLiftedCNF_unsat hm1 hF ⟨σ ∘ evAll, by rwa [CNF.eval_relabel] at hσ⟩
    · intro c hc
      obtain ⟨D0, hD0, rfl⟩ := List.mem_map.mp hc
      have hwid_eq : (D0.relabel evAll).width ≤ D0.width := by
        have hsub : (D0.relabel evAll).toFinset = D0.toFinset.image (Prod.map evAll id) := by
          ext l; simp [Clause.relabel]
        rw [Clause.width, Clause.width, hsub]
        exact card_image_le
      have hmax : max (2 * k) 3 = 2 * k := max_eq_left (by omega)
      exact hwid_eq.trans ((unaryLiftedCNF_width_le hk D0 hD0).trans hmax.le)
    · intro s hcp
      have h1 := (theorem_3_3 hn (isTotal_cnfSearch hF)).1
      have h2 := triDAG_composeInd_le_unaryLifted hm1 hF e evA evB
      have h3 := triDAG_bipartition_le_of_cuttingPlanes e hcp
      exact h1.trans (Nat.cast_le.mpr (h2.trans h3))

/-! ### Nondeterministic rectangle covers and mKW reductions (`paper.md:513-516`) -/

/-- A monochromatic rectangle cover of `S ⊆ X × Y × O` of size `N` (`paper.md:513`). -/
structure MonoRectCover {X Y O : Type*} (S : SearchProblem (X × Y) O) (N : ℕ) where
  /-- Alice's side `A i` of the `i`-th rectangle. -/
  alice : Fin N → Set X
  /-- Bob's side `B i` of the `i`-th rectangle. -/
  bob : Fin N → Set Y
  /-- Monochromatic output label `o i` of the `i`-th rectangle. -/
  out : Fin N → O
  /-- Every `(x, y)` is covered by at least one rectangle. -/
  cover : ∀ x y, ∃ i : Fin N, x ∈ alice i ∧ y ∈ bob i
  /-- Each rectangle `A i × B i` is monochromatic for `o i`. -/
  mono : ∀ i x y, x ∈ alice i → y ∈ bob i → S (x, y) (out i)

/-- **Standard mKW reduction from a monochromatic rectangle cover** (`paper.md:513`):
if `S` admits a monochromatic rectangle cover of size `N`, then there exists a monotone Boolean
function `f : (Fin N → Bool) → Bool` and a product reduction from `S` to `mKWSearch f`
(in particular `rect-DAG(S) ≤ rect-DAG(S_f)` and `tri-DAG(S) ≤ tri-DAG(S_f)`). -/
theorem exists_mKW_reduction_of_cover {X Y O : Type*} {S : SearchProblem (X × Y) O} {N : ℕ}
    (C : MonoRectCover S N) :
    ∃ (f : (Fin N → Bool) → Bool)
      (φX : X → {u : Fin N → Bool // f u = true})
      (φY : Y → {v : Fin N → Bool // f v = false}),
      Monotone f ∧
      ∀ x y i, mKWSearch f (φX x, φY y) i → S (x, y) (C.out i) := by
  classical
  let f : (Fin N → Bool) → Bool :=
    fun u => decide (∃ x : X, ∀ i : Fin N, x ∈ C.alice i → u i = true)
  have hf_mono : Monotone f := by
    intro u v huv
    by_cases hfu : f u = true
    · have hex : ∃ x : X, ∀ i, x ∈ C.alice i → u i = true := by
        simpa [f] using hfu
      obtain ⟨x, hx⟩ := hex
      have hfv : f v = true := by
        simp only [f, decide_eq_true_eq]
        refine ⟨x, fun i hi => ?_⟩
        have h1 := hx i hi
        have h2 := huv i
        rw [h1] at h2
        cases hv : v i
        · rw [hv] at h2; exact absurd (h2 rfl) (by decide)
        · rfl
      rw [hfu, hfv]
    · have hfu0 : f u = false := by cases h : f u <;> simp_all
      rw [hfu0]; exact Bool.false_le _
  let φX (x : X) : {u : Fin N → Bool // f u = true} :=
    ⟨fun i => decide (x ∈ C.alice i), by
      simp only [f, decide_eq_true_eq]
      exact ⟨x, fun i hi => by simp [hi]⟩⟩
  let φY (y : Y) : {v : Fin N → Bool // f v = false} :=
    ⟨fun i => decide (y ∉ C.bob i), by
      simp only [f, decide_eq_false_iff_not]
      rintro ⟨x, hx⟩
      obtain ⟨i, hxi, hyi⟩ := C.cover x y
      have := hx i hxi
      simp [hyi] at this⟩
  refine ⟨f, φX, φY, hf_mono, fun x y i h => ?_⟩
  rcases h with ⟨h1, h2⟩
  have hxi : x ∈ C.alice i := by simpa [φX] using h1
  have hyi : y ∈ C.bob i := by simpa [φY] using h2
  exact C.mono i x y hxi hyi

/-- **Section 8 mKW reduction for composed CNF search** (`paper.md:515`):
for any unsatisfiable `k`-CNF `F` on `n` variables with `ℓ = F.length` clauses and `1 ≤ m`,
`S_F ∘ IND_m^n` admits a monochromatic rectangle cover of size `≤ ℓ * m ^ k` (hence `≤ ℓ * (2m)^k`),
reducing `S_F ∘ IND_m^n` to `mKWSearch f` for a monotone function `f` on `N = ℓ * (2 * m) ^ k`
variables. -/
theorem exists_mKW_of_composeInd_cnf {n m k : ℕ} (hm : 1 ≤ m) {F : CNF (Fin n)}
    (hF : ¬ F.Satisfiable) (hk : ∀ c ∈ F, c.width ≤ k) :
    ∃ (f : (Fin (F.length * (2 * m) ^ k) → Bool) → Bool),
      Monotone f ∧
      rectDAG (composeInd m (cnfSearch F)) ≤ rectDAG (mKWSearch f) := by
  classical
  -- Index cover rectangles by `(idx : Fin F.length, α : Fin k → Fin m, dummy : Fin (2 ^ k))`.
  let Idx := Fin F.length × (Fin k → Fin m) × (Fin k → Bool)
  have hcard : Fintype.card Idx = F.length * (2 * m) ^ k := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    rw [mul_pow]; ring
  let eqv : Fin (F.length * (2 * m) ^ k) ≃ Idx := Fintype.equivOfCardEq (by simp [hcard])
  -- For each `idx : Fin F.length`, let `d = (F.get idx).dedup` (`d.length ≤ k`).
  let aliceR (q : Idx) : Set (Fin n → Fin m) :=
    let d := (F.get q.1).dedup
    {x | ∀ t : Fin d.length,
      x (d.get t).1 = q.2.1 ⟨t.val, lt_of_lt_of_le t.isLt (by
        have hlen : d.length = (F.get q.1).width := by
          rw [Clause.width, ← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
        exact hlen ▸ hk _ (List.get_mem F q.1))⟩}
  let bobR (q : Idx) : Set (Fin n → Fin m → Bool) :=
    let d := (F.get q.1).dedup
    {y | ∀ t : Fin d.length,
      y (d.get t).1 (q.2.1 ⟨t.val, lt_of_lt_of_le t.isLt (by
        have hlen : d.length = (F.get q.1).width := by
          rw [Clause.width, ← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
        exact hlen ▸ hk _ (List.get_mem F q.1))⟩) = !(d.get t).2}
  let cov : MonoRectCover (composeInd m (cnfSearch F)) (F.length * (2 * m) ^ k) := {
    alice := fun i => aliceR (eqv i)
    bob := fun i => bobR (eqv i)
    out := fun i => F.get (eqv i).1
    cover := fun x y => by
      obtain ⟨c, hcF, hcz⟩ := isTotal_cnfSearch hF (ind x y)
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hcF
      let d := (F.get idx).dedup
      let α : Fin k → Fin m := fun j =>
        if hj : j.val < d.length then x (d.get ⟨j.val, hj⟩).1 else ⟨0, hm⟩
      let q : Idx := (idx, α, fun _ => false)
      refine ⟨eqv.symm q, ?_, ?_⟩
      · rw [Equiv.apply_symm_apply]
        intro t
        dsimp only [aliceR, q, α, d] at t ⊢
        simp only [t.isLt, ↓reduceDIte]
      · rw [Equiv.apply_symm_apply]
        intro t
        dsimp only [bobR, q, α, d] at t ⊢
        simp only [t.isLt, ↓reduceDIte]
        have hmem : d.get t ∈ c := hidx ▸ List.mem_dedup.mp (List.get_mem d t)
        have hfalse := (clause_eval_eq_false_iff (ind x y) c).mp hcz (d.get t) hmem
        rw [ind_apply] at hfalse
        exact hfalse
    mono := fun i x y hx hy => by
      refine ⟨List.get_mem F (eqv i).1, (clause_eval_eq_false_iff (ind x y) _).mpr fun l hl => ?_⟩
      let d := (F.get (eqv i).1).dedup
      have hld : l ∈ d := List.mem_dedup.mpr hl
      obtain ⟨t, ht⟩ := List.mem_iff_get.mp hld
      have hx' := hx t
      have hy' := hy t
      rw [ind_apply, ← ht, hx']
      exact hy'
  }
  obtain ⟨f, φX, φY, hf_mono, hred⟩ := exists_mKW_reduction_of_cover cov
  refine ⟨f, hf_mono, ?_⟩
  have hne : Nonempty (FDAG (Rectangles {u : Fin (F.length * (2 * m) ^ k) → Bool // f u = true}
      {v : Fin (F.length * (2 * m) ^ k) → Bool // f v = false}) (mKWSearch f)) := by
    have : Nonempty {u : Fin (F.length * (2 * m) ^ k) → Bool // f u = true} :=
      ⟨φX (fun _ => ⟨0, hm⟩)⟩
    have : Nonempty {v : Fin (F.length * (2 * m) ^ k) → Bool // f v = false} :=
      ⟨φY (fun _ _ => false)⟩
    exact exists_rectDAG_of_isTotal_nonempty (isTotal_mKWSearch hf_mono)
  obtain ⟨D, hD⟩ := exists_rectDAG_eq hne
  rw [← hD]
  refine rectDAG_le_of_dag (D.comap (fun p => (φX p.1,
    φY p.2)) cov.out ?_ (fun p i hi => hred p.1 p.2 i hi))
  rintro R ⟨A, B, rfl⟩
  exact ⟨φX ⁻¹' A, φY ⁻¹' B, rfl⟩

end Papers.toc_v016a013
