module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part1_MLLPolyTime
public import PaperLib.Computability.CountingComplexity.CountingProblems

/-!
# Two-Bucket `OneInThreeSAT` to `MLL-` Reduction: Definitions and Completeness

Defines the two-bucket reduction `oneInThreeToMLL` from `Computability.OneInThreeSATInstance` to
unit-free multiplicative linear logic with mix (`MLL-`) and proves its completeness direction
(`mllProves_oneInThree_complete`), using only standard Lean axioms. Soundness and polynomial-time
NP-hardness transfer are established in `Part1_MLLHardnessSound` and `Part1_MLLHardnessPoly`.
-/

namespace Papers.arxiv_2012_01102

open Computability

public section

/-! ### 1. Two-Bucket `OneInThreeSAT` to `MLL-` Reduction Construction -/

/-- Right-nested `⅋`-fold of a nonempty list of `MLL-` formulas (defaulting to `.atom (.pos 0)`
on the empty list). -/
@[expose] public def parFold : List MLLFormula → MLLFormula
  | [] => .atom (.pos 0)
  | [φ] => φ
  | φ :: ψ :: rest => .par φ (parFold (ψ :: rest))

/-- Base atom indices placed in the `True` bucket (`0, …, n + m - 1`). -/
@[expose] public def bucketTAtoms (n m : ℕ) : List ℕ :=
  List.range (n + m)

/-- Base atom indices placed in the `False` bucket: one copy of each variable atom `0, …, n - 1`
and two copies of each clause atom `n, …, n + m - 1`. -/
@[expose] public def bucketFAtoms (n m : ℕ) : List ℕ :=
  List.range (n + m) ++ (List.range m).map (n + ·)

/-- The `True` bucket formula: `⅋`-fold of negated base atoms for all variables and clauses. -/
@[expose] public def bucketT (n m : ℕ) : MLLFormula :=
  parFold ((bucketTAtoms n m).map fun a ↦ .atom (.neg a))

/-- The `False` bucket formula: `⅋`-fold of negated base atoms (once per variable, twice per
clause). -/
@[expose] public def bucketF (n m : ℕ) : MLLFormula :=
  parFold ((bucketFAtoms n m).map fun a ↦ .atom (.neg a))

/-- Starting variable index for the auxiliary chain atoms of literal `(v, pol)` (`≥ n + m`,
strictly disjoint across distinct `(v, pol)` and from all base atoms `< n + m`). -/
@[expose] public def chainBase (n m v : ℕ) (pol : Bool) : ℕ :=
  n + m + (2 * v + cond pol 0 1) * (1 + 3 * m)

/-- Clause atom occurrences of literal `(v, pol)` in clause `c` (with multiplicity `0..3`). -/
@[expose] public def litClauseAtoms (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) (c : ℕ) :
    List ℕ :=
  (if oneInThreeLit1Var Ψ c = v ∧ oneInThreeLit1Pol Ψ c = pol then [Ψ.numVars + c] else []) ++
  (if oneInThreeLit2Var Ψ c = v ∧ oneInThreeLit2Pol Ψ c = pol then [Ψ.numVars + c] else []) ++
  (if oneInThreeLit3Var Ψ c = v ∧ oneInThreeLit3Pol Ψ c = pol then [Ψ.numVars + c] else [])

/-- Complete list of positive base atoms owned by literal `(v, pol)`: its variable atom `v`
followed by all clause atom occurrences across `0 ≤ c < Ψ.clauses.length`. -/
@[expose] public def itemBaseAtoms (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) : List ℕ :=
  v :: (List.range Ψ.clauses.length).flatMap (litClauseAtoms Ψ v pol)

/-- The `r`-th chain-locked piece (`0 ≤ r < bs.length`) for a nonempty list `bs` of base atoms
linked by fresh chain atoms starting at `base`. -/
@[expose] public def chainPiece (bs : List ℕ) (base r : ℕ) : MLLFormula :=
  let b := bs.getD r 0
  if bs.length ≤ 1 then .atom (.pos b)
  else if r = 0 then .tens (.atom (.pos b)) (.atom (.pos base))
  else if r + 1 < bs.length then
    .tens (.atom (.neg (base + (r - 1)))) (.tens (.atom (.pos b)) (.atom (.pos (base + r))))
  else .tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos b))

/-- List of all chain-locked pieces for base-atom list `bs` at offset `base`. -/
@[expose] public def chainPieces (bs : List ℕ) (base : ℕ) : List MLLFormula :=
  (List.range bs.length).map (chainPiece bs base)

/-- The `⅋`-fold of all chain-locked pieces for literal `(v, pol)`. -/
@[expose] public def litItemFormula (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) :
    MLLFormula :=
  parFold (chainPieces (itemBaseAtoms Ψ v pol) (chainBase Ψ.numVars Ψ.clauses.length v pol))

/-- The `⅋`-fold of all `2 * Ψ.numVars` literal items (indexed by `s = 2 * v + cond pol 0 1`). -/
@[expose] public def allLitItemsFormula (Ψ : OneInThreeSATInstance) : MLLFormula :=
  parFold ((List.range (2 * Ψ.numVars)).map fun s ↦
    litItemFormula Ψ (s / 2) (decide (s % 2 = 0)))

/-- Polynomial-time many-one reduction from `OneInThreeSAT` to unit-free `MLL-` provability. -/
public def oneInThreeToMLL (Ψ : OneInThreeSATInstance) : MLLFormula :=
  if Ψ.numVars = 0 then
    if Ψ.clauses.length = 0 then .par (.atom (.neg 0)) (.atom (.pos 0))
    else .atom (.pos 0)
  else
    .par (.tens (bucketT Ψ.numVars Ψ.clauses.length) (bucketF Ψ.numVars Ψ.clauses.length))
      (allLitItemsFormula Ψ)

public theorem oneInThreeToMLL_def (Ψ : OneInThreeSATInstance) :
    oneInThreeToMLL Ψ =
      if Ψ.numVars = 0 then
        if Ψ.clauses.length = 0 then .par (.atom (.neg 0)) (.atom (.pos 0))
        else .atom (.pos 0)
      else
        .par (.tens (bucketT Ψ.numVars Ψ.clauses.length) (bucketF Ψ.numVars Ψ.clauses.length))
          (allLitItemsFormula Ψ) := by rfl

public theorem parFold_nil : parFold [] = .atom (.pos 0) := rfl

public theorem parFold_singleton (φ : MLLFormula) : parFold [φ] = φ := rfl

public theorem parFold_cons_cons (φ ψ : MLLFormula) (rest : List MLLFormula) :
    parFold (φ :: ψ :: rest) = .par φ (parFold (ψ :: rest)) := rfl

public theorem bucketTAtoms_def (n m : ℕ) : bucketTAtoms n m = List.range (n + m) := rfl

public theorem bucketFAtoms_def (n m : ℕ) :
    bucketFAtoms n m = List.range (n + m) ++ (List.range m).map (n + ·) := rfl

public theorem bucketT_def (n m : ℕ) :
    bucketT n m = parFold ((bucketTAtoms n m).map fun a ↦ .atom (.neg a)) := rfl

public theorem bucketF_def (n m : ℕ) :
    bucketF n m = parFold ((bucketFAtoms n m).map fun a ↦ .atom (.neg a)) := rfl

public theorem chainBase_def (n m v : ℕ) (pol : Bool) :
    chainBase n m v pol = n + m + (2 * v + cond pol 0 1) * (1 + 3 * m) := rfl

public theorem litClauseAtoms_def (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) (c : ℕ) :
    litClauseAtoms Ψ v pol c =
      (if oneInThreeLit1Var Ψ c = v ∧ oneInThreeLit1Pol Ψ c = pol then [Ψ.numVars + c] else []) ++
      (if oneInThreeLit2Var Ψ c = v ∧ oneInThreeLit2Pol Ψ c = pol then [Ψ.numVars + c] else []) ++
      (if oneInThreeLit3Var Ψ c = v ∧ oneInThreeLit3Pol Ψ c = pol then [Ψ.numVars + c] else []) :=
  rfl

public theorem itemBaseAtoms_def (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) :
    itemBaseAtoms Ψ v pol = v :: (List.range Ψ.clauses.length).flatMap (litClauseAtoms Ψ v pol) :=
  rfl

public theorem chainPiece_def (bs : List ℕ) (base r : ℕ) :
    chainPiece bs base r =
      let b := bs.getD r 0
      if bs.length ≤ 1 then .atom (.pos b)
      else if r = 0 then .tens (.atom (.pos b)) (.atom (.pos base))
      else if r + 1 < bs.length then
        .tens (.atom (.neg (base + (r - 1)))) (.tens (.atom (.pos b)) (.atom (.pos (base + r))))
      else .tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos b)) := rfl

public theorem chainPieces_def (bs : List ℕ) (base : ℕ) :
    chainPieces bs base = (List.range bs.length).map (chainPiece bs base) := rfl

public theorem litItemFormula_def (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) :
    litItemFormula Ψ v pol =
      parFold (chainPieces (itemBaseAtoms Ψ v pol) (chainBase Ψ.numVars Ψ.clauses.length v pol)) :=
  rfl

public theorem allLitItemsFormula_def (Ψ : OneInThreeSATInstance) :
    allLitItemsFormula Ψ =
      parFold ((List.range (2 * Ψ.numVars)).map fun s ↦
        litItemFormula Ψ (s / 2) (decide (s % 2 = 0))) := rfl

/-! ### 2. Shared Structural and Counting Helpers -/

/-- `⅋`-fold invertibility in `MLL-`. -/
public theorem mllProves_parFold_iff {L : List MLLFormula} (hL : L ≠ []) (Γ : MLLSequent) :
    MLLProves (parFold L ::ₘ Γ) ↔ MLLProves ((L : MLLSequent) + Γ) := by
  induction L generalizing Γ with
  | nil => exact absurd rfl hL
  | cons φ rest ih =>
    cases rest with
    | nil =>
      change MLLProves (φ ::ₘ Γ) ↔ MLLProves (({φ} : MLLSequent) + Γ)
      simp
    | cons ψ rest' =>
      have hne : ψ :: rest' ≠ [] := List.cons_ne_nil _ _
      change MLLProves (.par φ (parFold (ψ :: rest')) ::ₘ Γ) ↔
        MLLProves (((φ :: ψ :: rest' : List MLLFormula) : MLLSequent) + Γ)
      have hseq : ((ψ :: rest' : List MLLFormula) : MLLSequent) + (φ ::ₘ Γ) =
          ((φ :: ψ :: rest' : List MLLFormula) : MLLSequent) + Γ := by
        rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_coe]
      constructor
      · intro h
        have h1 := mllProves_par_inv.mp h
        rw [Multiset.cons_swap] at h1
        have h2 := (ih hne (φ ::ₘ Γ)).mp h1
        rwa [hseq] at h2
      · intro h
        apply MLLProves.par
        rw [Multiset.cons_swap]
        apply (ih hne (φ ::ₘ Γ)).mpr
        rwa [hseq]

/-- Nested `⅋`-fold invertibility over a mapped list of nonempty blocks. -/
public theorem mllProves_parFold_map_iff {α : Type*} (xs : List α) (f : α → List MLLFormula)
    (hxs : xs ≠ []) (hf : ∀ x ∈ xs, f x ≠ []) (Γ : MLLSequent) :
    MLLProves (parFold (xs.map fun x ↦ parFold (f x)) ::ₘ Γ) ↔
      MLLProves (((xs.flatMap f : List MLLFormula) : MLLSequent) + Γ) := by
  induction xs generalizing Γ with
  | nil => exact absurd rfl hxs
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, parFold, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact mllProves_parFold_iff (hf x (by simp)) Γ
    | cons y rest' =>
      have hne : y :: rest' ≠ [] := List.cons_ne_nil _ _
      have hfx : f x ≠ [] := hf x (by simp)
      have hfy : ∀ z ∈ y :: rest', f z ≠ [] := fun z hz ↦ hf z (by simp [hz])
      simp only [List.map_cons, parFold]
      constructor
      · intro h
        have h1 := mllProves_par_inv.mp h
        have h2 := (mllProves_parFold_iff hfx _).mp h1
        have h3 : MLLProves (parFold ((y :: rest').map fun x ↦ parFold (f x)) ::ₘ
            ((f x : MLLSequent) + Γ)) := by
          simpa [add_comm, add_left_comm, add_assoc] using h2
        have h4 := (ih hne hfy ((f x : MLLSequent) + Γ)).mp h3
        simpa [List.flatMap_cons, add_comm, add_left_comm, add_assoc] using h4
      · intro h
        apply MLLProves.par
        apply (mllProves_parFold_iff hfx _).mpr
        have h4 : MLLProves ((((y :: rest').flatMap f : List MLLFormula) : MLLSequent) +
            ((f x : MLLSequent) + Γ)) := by
          simpa [List.flatMap_cons, add_comm, add_left_comm, add_assoc] using h
        have h3 := (ih hne hfy ((f x : MLLSequent) + Γ)).mpr h4
        simpa [add_comm, add_left_comm, add_assoc] using h3

/-- Sum over `List.range k` equals the `Finset.range k` sum. -/
public theorem list_sum_map_range_eq_finset_sum (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- Multiplicity of `x` in `litClauseAtoms Ψ v pol c`. -/
public theorem count_litClauseAtoms (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool)
    {c : ℕ} (hc : c < Ψ.clauses.length) (x : ℕ) :
    (litClauseAtoms Ψ v pol c).count x =
      if x = Ψ.numVars + c then
        (if (Ψ.clauses[c]'hc).1.1.val = v ∧ (Ψ.clauses[c]'hc).1.2 = pol then 1 else 0) +
        (if (Ψ.clauses[c]'hc).2.1.1.val = v ∧ (Ψ.clauses[c]'hc).2.1.2 = pol then 1 else 0) +
        (if (Ψ.clauses[c]'hc).2.2.1.val = v ∧ (Ψ.clauses[c]'hc).2.2.2 = pol then 1 else 0)
      else 0 := by
  rw [litClauseAtoms, oneInThreeLit1Var_of_lt hc, oneInThreeLit1Pol_of_lt hc,
    oneInThreeLit2Var_of_lt hc, oneInThreeLit2Pol_of_lt hc,
    oneInThreeLit3Var_of_lt hc, oneInThreeLit3Pol_of_lt hc]
  simp only [List.count_append]
  by_cases hx : x = Ψ.numVars + c
  · subst hx
    simp only [↓reduceIte]
    split_ifs <;> simp
  · have hne : Ψ.numVars + c ≠ x := Ne.symm hx
    simp only [hx, ↓reduceIte]
    split_ifs <;> simp [hne]

/-- Multiplicity of `x` in `itemBaseAtoms Ψ v pol`. -/
public theorem count_itemBaseAtoms (Ψ : OneInThreeSATInstance) {v : ℕ} (_hv : v < Ψ.numVars)
    (pol : Bool) (x : ℕ) :
    (itemBaseAtoms Ψ v pol).count x =
      (if x = v then 1 else 0) +
        if _hx : Ψ.numVars ≤ x ∧ x < Ψ.numVars + Ψ.clauses.length then
          (litClauseAtoms Ψ v pol (x - Ψ.numVars)).count x
        else 0 := by
  rw [itemBaseAtoms, List.count_cons, List.count_flatMap, list_sum_map_range_eq_finset_sum,
    add_comm]
  congr 1
  · by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv, Ne.symm hxv]
  · have hzero : ∀ c < Ψ.clauses.length,
        x ≠ Ψ.numVars + c → (litClauseAtoms Ψ v pol c).count x = 0 := by
      intro c hc hne
      rw [count_litClauseAtoms Ψ v pol hc]
      simp only [hne, ↓reduceIte]
    by_cases hx : Ψ.numVars ≤ x ∧ x < Ψ.numVars + Ψ.clauses.length
    · simp only [hx.1, hx.2, and_self, ↓reduceDIte]
      set c₀ := x - Ψ.numVars
      have hc₀ : c₀ < Ψ.clauses.length := by omega
      exact Finset.sum_eq_single c₀
        (fun c hc hne ↦ hzero c (Finset.mem_range.mp hc) (by omega))
        (fun hnot ↦ absurd (Finset.mem_range.mpr hc₀) hnot)
    · simp only [hx, ↓reduceDIte]
      exact Finset.sum_eq_zero fun c hc ↦
        have hclt : c < Ψ.clauses.length := Finset.mem_range.mp hc
        hzero c hclt (by omega)

/-! ### 3. Completeness of the Reduction -/

private lemma mllProves_ax_pair (a : Atom) :
    MLLProves ((.atom a) ::ₘ (.atom (atomDual a)) ::ₘ 0) :=
  MLLProves.ax a

private lemma mllProves_ax_pair_comm (a : Atom) :
    MLLProves ((.atom (atomDual a)) ::ₘ (.atom a) ::ₘ 0) := by
  rw [Multiset.cons_swap]
  exact MLLProves.ax a

private lemma mllProves_chainTail (bs : List ℕ) (base : ℕ) :
    ∀ k, 1 ≤ k → k ≤ bs.length - 1 →
      MLLProves (.atom (.pos (base + (bs.length - 1 - k))) ::ₘ
        ((((List.range k).map fun t ↦ MLLFormula.atom (.neg (bs.getD (bs.length - k + t) 0))) :
          MLLSequent) +
          (((List.range k).map fun t ↦ chainPiece bs base (bs.length - k + t)) : MLLSequent))) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ hle
    have hlen2 : 2 ≤ bs.length := by omega
    rcases eq_or_ne k 0 with rfl | hk0
    · set b := bs.getD (bs.length - 1) 0
      have hpiece : chainPiece bs base (bs.length - 1) =
          .tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos b)) := by
        have h1 : ¬ bs.length ≤ 1 := by omega
        have h2 : bs.length - 1 ≠ 0 := by omega
        have h3 : ¬ (bs.length - 1 + 1 < bs.length) := by omega
        simp [chainPiece, h1, h2, h3, b]
      have hsub : bs.length - 1 - 1 = bs.length - 2 := by omega
      change MLLProves (.atom (.pos (base + (bs.length - 1 - 1))) ::ₘ
        ((((List.range 1).map fun t ↦ MLLFormula.atom (.neg (bs.getD (bs.length - 1 + t) 0))) :
          MLLSequent) +
          (((List.range 1).map fun t ↦ chainPiece bs base (bs.length - 1 + t)) : MLLSequent)))
      rw [List.range_one, List.map_singleton, List.map_singleton, add_zero, hpiece, hsub,
        Multiset.coe_singleton, Multiset.coe_singleton]
      have hseq :
          .atom (.pos (base + (bs.length - 2))) ::ₘ
            (({.atom (.neg b)} : MLLSequent) +
              {.tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos b))}) =
          .tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos b)) ::ₘ
            (({.atom (.pos (base + (bs.length - 2)))} : MLLSequent) + {.atom (.neg b)}) := by
        ext φ
        simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]
        omega
      rw [hseq]
      exact MLLProves.tens
        (mllProves_ax_pair_comm (.pos (base + (bs.length - 2))))
        (mllProves_ax_pair (.pos b))
    · set r := bs.length - (k + 1)
      set b := bs.getD r 0
      have hr1 : 1 ≤ r := by omega
      have hr2 : r + 1 < bs.length := by omega
      have hrsub : r - 1 = bs.length - 1 - (k + 1) := by omega
      have hpiece : chainPiece bs base r =
          .tens (.atom (.neg (base + (r - 1))))
            (.tens (.atom (.pos b)) (.atom (.pos (base + r)))) := by
        have h1 : ¬ bs.length ≤ 1 := by omega
        have h2 : r ≠ 0 := by omega
        simp [chainPiece, h1, h2, hr2, b]
      have hnegs :
          ((List.range (k + 1)).map fun t ↦ MLLFormula.atom (.neg (bs.getD (r + t) 0))) =
            .atom (.neg b) ::
              ((List.range k).map fun t ↦ MLLFormula.atom (.neg (bs.getD (bs.length - k +
                t) 0))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        dsimp only [Function.comp_apply]
        congr 2; congr 1; omega
      have hpieces :
          ((List.range (k + 1)).map fun t ↦ chainPiece bs base (r + t)) =
            chainPiece bs base r ::
              ((List.range k).map fun t ↦ chainPiece bs base (bs.length - k + t)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        dsimp only [Function.comp_apply]
        congr 1; omega
      change MLLProves (.atom (.pos (base + (bs.length - 1 - (k + 1)))) ::ₘ
        ((((List.range (k + 1)).map fun t ↦ MLLFormula.atom (.neg (bs.getD (r + t) 0))) :
          MLLSequent) +
          (((List.range (k + 1)).map fun t ↦ chainPiece bs base (r + t)) : MLLSequent)))
      rw [hnegs, hpieces, hpiece, ← hrsub, ← Multiset.cons_coe, ← Multiset.cons_coe]
      set negTail : MLLSequent :=
        (((List.range k).map fun t ↦ MLLFormula.atom (.neg (bs.getD (bs.length - k + t) 0))) :
          MLLSequent)
      set pieceTail : MLLSequent :=
        (((List.range k).map fun t ↦ chainPiece bs base (bs.length - k + t)) : MLLSequent)
      have hseq1 :
          .atom (.pos (base + (r - 1))) ::ₘ
            ((.atom (.neg b) ::ₘ negTail) +
              (.tens (.atom (.neg (base + (r - 1))))
                (.tens (.atom (.pos b)) (.atom (.pos (base + r)))) ::ₘ pieceTail)) =
          .tens (.atom (.neg (base + (r - 1))))
            (.tens (.atom (.pos b)) (.atom (.pos (base + r)))) ::ₘ
            (({.atom (.pos (base + (r - 1)))} : MLLSequent) +
              (.atom (.neg b) ::ₘ (negTail + pieceTail))) := by
        rw [Multiset.add_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap]
      rw [hseq1]
      apply MLLProves.tens (mllProves_ax_pair_comm (.pos (base + (r - 1))))
      have hseq2 :
          .tens (.atom (.pos b)) (.atom (.pos (base + r))) ::ₘ
            (.atom (.neg b) ::ₘ (negTail + pieceTail)) =
          .tens (.atom (.pos b)) (.atom (.pos (base + r))) ::ₘ
            (({.atom (.neg b)} : MLLSequent) + (negTail + pieceTail)) := by
        rw [Multiset.singleton_add]
      rw [hseq2]
      apply MLLProves.tens (mllProves_ax_pair (.pos b))
      have hih := ih (by omega) (by omega)
      have hreq : bs.length - 1 - k = r := by omega
      rwa [hreq] at hih

private lemma mllProves_chain (bs : List ℕ) (base : ℕ) (hbs : 1 ≤ bs.length) :
    MLLProves (((bs.map fun b ↦ .atom (.neg b) : List MLLFormula) : MLLSequent) +
      (chainPieces bs base : MLLSequent)) := by
  have hneg_eq : (bs.map fun b ↦ MLLFormula.atom (.neg b)) =
      (List.range bs.length).map fun t ↦ MLLFormula.atom (.neg (bs.getD t 0)) := by
    refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem (hn := by simpa using ht)]
  rw [hneg_eq]
  by_cases h1 : bs.length = 1
  · set b := bs.getD 0 0
    have hp0 : chainPiece bs base 0 = .atom (.pos b) := by
      simp [chainPiece, h1, b]
    rw [chainPieces, h1]
    simp only [List.range_one, List.map_singleton, hp0, Multiset.coe_singleton]
    have hseq :
        ({.atom (.neg b)} : MLLSequent) + {.atom (.pos b)} =
          .atom (.pos b) ::ₘ .atom (.neg b) ::ₘ 0 := by
      rw [add_comm]; rfl
    rw [hseq]
    exact MLLProves.ax (.pos b)
  · have hlen2 : 2 ≤ bs.length := by omega
    set b0 := bs.getD 0 0
    have hp0 : chainPiece bs base 0 = .tens (.atom (.pos b0)) (.atom (.pos base)) := by
      have hnot1 : ¬ bs.length ≤ 1 := by omega
      simp [chainPiece, hnot1, b0]
    have hnegs :
        ((List.range bs.length).map fun t ↦ MLLFormula.atom (.neg (bs.getD t 0))) =
          .atom (.neg b0) ::
            ((List.range (bs.length - 1)).map fun t ↦
              MLLFormula.atom (.neg (bs.getD (bs.length - (bs.length - 1) + t) 0))) := by
      rw [show bs.length = (bs.length - 1) + 1 by omega, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      dsimp only [Function.comp_apply]
      congr 2; congr 1; omega
    have hpieces :
        chainPieces bs base =
          chainPiece bs base 0 ::
            ((List.range (bs.length - 1)).map fun t ↦
              chainPiece bs base (bs.length - (bs.length - 1) + t)) := by
      rw [chainPieces, show bs.length = (bs.length - 1) + 1 by omega, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; omega
    rw [hnegs, hpieces, hp0, ← Multiset.cons_coe, ← Multiset.cons_coe]
    set negTail : MLLSequent :=
      (((List.range (bs.length - 1)).map fun t ↦
        MLLFormula.atom (.neg (bs.getD (bs.length - (bs.length - 1) + t) 0))) : MLLSequent)
    set pieceTail : MLLSequent :=
      (((List.range (bs.length - 1)).map fun t ↦
        chainPiece bs base (bs.length - (bs.length - 1) + t)) : MLLSequent)
    have hseq :
        (.atom (.neg b0) ::ₘ negTail) +
          (.tens (.atom (.pos b0)) (.atom (.pos base)) ::ₘ pieceTail) =
        .tens (.atom (.pos b0)) (.atom (.pos base)) ::ₘ
          (({.atom (.neg b0)} : MLLSequent) + (negTail + pieceTail)) := by
      rw [Multiset.add_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [hseq]
    apply MLLProves.tens (mllProves_ax_pair (.pos b0))
    have hch := mllProves_chainTail bs base (bs.length - 1) (by omega) le_rfl
    have hsub0 : bs.length - 1 - (bs.length - 1) = 0 := Nat.sub_self _
    rwa [hsub0, add_zero] at hch

private lemma mllProves_mix_finset {ι : Type*} (S : Finset ι)
    (hS : S.Nonempty) (F : ι → MLLSequent) (hF : ∀ i ∈ S, MLLProves (F i)) :
    MLLProves (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    by_cases hs : s.Nonempty
    · exact MLLProves.mix (hF a (Finset.mem_insert_self a s))
        (ih hs fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, add_zero]
      exact hF a (Finset.mem_insert_self a s)

private lemma multiset_map_finset_sum {ι α β : Type*} (S : Finset ι) (f : α → β)
    (g : ι → Multiset α) :
    (∑ i ∈ S, (g i).map f) = (∑ i ∈ S, g i).map f := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Multiset.map_add, ih]

private lemma sum_range_two_mul (f : ℕ → MLLSequent) (k : ℕ) :
    (∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1))) = ∑ s ∈ Finset.range (2 * k), f s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private lemma sum_itemBaseAtoms_eq_bucket (Ψ : OneInThreeSATInstance)
    (τ : Fin Ψ.numVars → Bool) (hτ : ∀ c ∈ Ψ.clauses, c.Satisfies τ) :
    (∑ v : Fin Ψ.numVars, ((itemBaseAtoms Ψ v.1 (τ v) : List ℕ) : Multiset ℕ)) =
      (bucketTAtoms Ψ.numVars Ψ.clauses.length : Multiset ℕ) ∧
    (∑ v : Fin Ψ.numVars, ((itemBaseAtoms Ψ v.1 (!(τ v)) : List ℕ) : Multiset ℕ)) =
      (bucketFAtoms Ψ.numVars Ψ.clauses.length : Multiset ℕ) := by
  have hsum_clause : ∀ (f : Fin Ψ.numVars → Bool) (c : ℕ) (hc : c < Ψ.clauses.length),
      (∑ v : Fin Ψ.numVars, (litClauseAtoms Ψ v.1 (f v) c).count (Ψ.numVars + c)) =
        (if f (Ψ.clauses[c]'hc).1.1 = (Ψ.clauses[c]'hc).1.2 then 1 else 0) +
        (if f (Ψ.clauses[c]'hc).2.1.1 = (Ψ.clauses[c]'hc).2.1.2 then 1 else 0) +
        (if f (Ψ.clauses[c]'hc).2.2.1 = (Ψ.clauses[c]'hc).2.2.2 then 1 else 0) := by
    intro f c hc
    have hpoint : ∀ (l : OneInThreeLiteral Ψ.numVars),
        (∑ v : Fin Ψ.numVars, if l.1.val = v.val ∧ l.2 = f v then 1 else 0) =
          if f l.1 = l.2 then 1 else 0 := by
      intro l
      rw [Finset.sum_eq_single l.1]
      · simp [eq_comm]
      · intro v _ hne
        have hval : l.1.val ≠ v.val := fun h ↦ hne (Fin.ext h.symm)
        simp [hval]
      · intro hnot; exact absurd (Finset.mem_univ l.1) hnot
    simp only [count_litClauseAtoms Ψ _ _ hc, ↓reduceIte, Finset.sum_add_distrib]
    rw [hpoint, hpoint, hpoint]
  have hcheck : ∀ (f : Fin Ψ.numVars → Bool) (B : List ℕ),
      (∀ x < Ψ.numVars, B.count x = 1) →
      (∀ c (hc : c < Ψ.clauses.length),
        B.count (Ψ.numVars + c) =
          (if f (Ψ.clauses[c]'hc).1.1 = (Ψ.clauses[c]'hc).1.2 then 1 else 0) +
          (if f (Ψ.clauses[c]'hc).2.1.1 = (Ψ.clauses[c]'hc).2.1.2 then 1 else 0) +
          (if f (Ψ.clauses[c]'hc).2.2.1 = (Ψ.clauses[c]'hc).2.2.2 then 1 else 0)) →
      (∀ x, Ψ.numVars + Ψ.clauses.length ≤ x → B.count x = 0) →
      (∑ v : Fin Ψ.numVars, ((itemBaseAtoms Ψ v.1 (f v) : List ℕ) : Multiset ℕ)) =
        (B : Multiset ℕ) := by
    intro f B hBvar hBcl hBhi
    ext x
    rw [Multiset.count_sum', Multiset.coe_count]
    simp only [Multiset.coe_count, count_itemBaseAtoms Ψ (Fin.isLt _) _ x,
      Finset.sum_add_distrib]
    by_cases hv : x < Ψ.numVars
    · have hnot : ¬ (Ψ.numVars ≤ x ∧ x < Ψ.numVars + Ψ.clauses.length) := by omega
      simp only [hnot, ↓reduceDIte, Finset.sum_const_zero, add_zero, hBvar x hv]
      rw [Finset.sum_eq_single (⟨x, hv⟩ : Fin Ψ.numVars)]
      · simp
      · intro v _ hne; have : x ≠ v.val := fun h ↦ hne (Fin.ext h.symm); simp [this]
      · intro hnot'; exact absurd (Finset.mem_univ _) hnot'
    · have hvar0 : (∑ v : Fin Ψ.numVars, if x = v.1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [show x ≠ v.1 by omega]
      rw [hvar0, zero_add]
      by_cases hc : x < Ψ.numVars + Ψ.clauses.length
      · have hx1 : Ψ.numVars ≤ x := by omega
        simp only [hx1, hc, and_self, ↓reduceDIte]
        set c := x - Ψ.numVars
        have hclt : c < Ψ.clauses.length := by omega
        have hxeq : x = Ψ.numVars + c := by omega
        rw [hxeq, hBcl c hclt, hsum_clause f c hclt]
      · have hnot : ¬ (Ψ.numVars ≤ x ∧ x < Ψ.numVars + Ψ.clauses.length) := by omega
        simp only [hnot, ↓reduceDIte, Finset.sum_const_zero]
        exact (hBhi x (by omega)).symm
  constructor
  · refine hcheck τ (bucketTAtoms Ψ.numVars Ψ.clauses.length)
      (fun x hx ↦ by
        rw [bucketTAtoms, List.Nodup.count List.nodup_range]
        simp [List.mem_range, show x < Ψ.numVars + Ψ.clauses.length by omega])
      (fun c hc ↦ ?_)
      (fun x hx ↦ by
        rw [bucketTAtoms, List.Nodup.count List.nodup_range]
        simp only [List.mem_range, show ¬ x < Ψ.numVars + Ψ.clauses.length by omega, ↓reduceIte])
    rw [bucketTAtoms, List.Nodup.count List.nodup_range]
    simp only [List.mem_range, show Ψ.numVars + c < Ψ.numVars + Ψ.clauses.length by omega,
      ↓reduceIte]
    have hsat := (OneInThreeClause.satisfies_iff).mp (hτ (Ψ.clauses[c]'hc) (List.getElem_mem hc))
    rcases hsat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
  · refine hcheck (fun v ↦ !(τ v)) (bucketFAtoms Ψ.numVars Ψ.clauses.length)
      (fun x hx ↦ by
        rw [bucketFAtoms, List.count_append, List.Nodup.count List.nodup_range]
        simp only [List.mem_range, show x < Ψ.numVars + Ψ.clauses.length by omega, ↓reduceIte]
        have hz : ((List.range Ψ.clauses.length).map (Ψ.numVars + ·)).count x = 0 := by
          rw [List.count_eq_zero]
          simp only [List.mem_map, List.mem_range, not_exists, not_and]; intro k _; omega
        rw [hz, add_zero])
      (fun c hc ↦ ?_)
      (fun x hx ↦ by
        rw [bucketFAtoms, List.count_append, List.Nodup.count List.nodup_range]
        simp only [List.mem_range, show ¬ x < Ψ.numVars + Ψ.clauses.length by omega, ↓reduceIte,
          zero_add]
        rw [List.count_eq_zero]
        simp only [List.mem_map, List.mem_range, not_exists, not_and]; intro k hk; omega)
    rw [bucketFAtoms, List.count_append, List.Nodup.count List.nodup_range]
    simp only [List.mem_range, show Ψ.numVars + c < Ψ.numVars + Ψ.clauses.length by omega,
      ↓reduceIte]
    have hmap_cnt : ((List.range Ψ.clauses.length).map (Ψ.numVars + ·)).count (Ψ.numVars + c) =
      1 := by
      have hnd : ((List.range Ψ.clauses.length).map (Ψ.numVars + ·)).Nodup :=
        List.nodup_range.map (fun _ _ h ↦ Nat.add_left_cancel h)
      rw [List.Nodup.count hnd]
      simp only [List.mem_map, List.mem_range]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨c, hc, rfl⟩ h
    rw [hmap_cnt]
    have hsat := (OneInThreeClause.satisfies_iff).mp (hτ (Ψ.clauses[c]'hc) (List.getElem_mem hc))
    have hneg_iff : ∀ a b : Bool, ((!a) = b) ↔ a ≠ b := by decide
    rcases hsat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp [hneg_iff, h1, h2, h3]

/-- Completeness of `oneInThreeToMLL`: every satisfiable `OneInThreeSAT` instance maps to an
`MLL-`-provable formula. -/
public theorem mllProves_oneInThree_complete {Ψ : OneInThreeSATInstance}
    (hpos : 0 < countOneInThreeSAT Ψ) :
    MLLProves {oneInThreeToMLL Ψ} := by
  rw [countOneInThreeSAT_def, Finset.card_pos] at hpos
  obtain ⟨τ, hτmem⟩ := hpos
  have hτ : ∀ c ∈ Ψ.clauses, c.Satisfies τ := (Finset.mem_filter.mp hτmem).2
  by_cases hn0 : Ψ.numVars = 0
  · have hcl : Ψ.clauses.length = 0 := by
      cases h : Ψ.clauses with
      | nil => rfl
      | cons c _ => exact absurd c.1.1.isLt (by omega)
    rw [oneInThreeToMLL_def]
    simp only [hn0, hcl, ↓reduceIte]
    exact MLLProves.par (MLLProves.ax (.neg 0))
  · rw [oneInThreeToMLL_def]
    simp only [hn0, ↓reduceIte]
    have hn_pos : 1 ≤ Ψ.numVars := by omega
    have hne_fin : (Finset.univ : Finset (Fin Ψ.numVars)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hbase_eq := sum_itemBaseAtoms_eq_bucket Ψ τ hτ
    let ΓT : MLLSequent :=
      ∑ v : Fin Ψ.numVars,
        (chainPieces (itemBaseAtoms Ψ v.1 (τ v))
          (chainBase Ψ.numVars Ψ.clauses.length v.1 (τ v)) : MLLSequent)
    let ΓF : MLLSequent :=
      ∑ v : Fin Ψ.numVars,
        (chainPieces (itemBaseAtoms Ψ v.1 (!(τ v)))
          (chainBase Ψ.numVars Ψ.clauses.length v.1 (!(τ v))) : MLLSequent)
    have hT : MLLProves (bucketT Ψ.numVars Ψ.clauses.length ::ₘ ΓT) := by
      have hmix := mllProves_mix_finset Finset.univ hne_fin
        (fun v : Fin Ψ.numVars ↦
          (((itemBaseAtoms Ψ v.1 (τ v)).map fun b ↦ MLLFormula.atom (.neg b)) : MLLSequent) +
            (chainPieces (itemBaseAtoms Ψ v.1 (τ v))
              (chainBase Ψ.numVars Ψ.clauses.length v.1 (τ v)) : MLLSequent))
        (fun v _ ↦ mllProves_chain _ _ (by simp [itemBaseAtoms]))
      rw [Finset.sum_add_distrib] at hmix
      have hmap :
          (∑ v : Fin Ψ.numVars,
            (((itemBaseAtoms Ψ v.1 (τ v)).map fun b ↦ MLLFormula.atom (.neg b)) : MLLSequent)) =
          (((bucketTAtoms Ψ.numVars Ψ.clauses.length).map fun b ↦ MLLFormula.atom (.neg b)) :
            MLLSequent) := by
        have h1 : ∀ (L : List ℕ),
            (((L.map fun b ↦ MLLFormula.atom (.neg b)) : List MLLFormula) : MLLSequent) =
              ((L : Multiset ℕ).map fun b ↦ MLLFormula.atom (.neg b)) := fun _ ↦ rfl
        simp only [h1]
        rw [multiset_map_finset_sum, hbase_eq.1]
      rw [hmap] at hmix
      rw [bucketT]
      exact (mllProves_parFold_iff (by simp [bucketTAtoms]; omega) ΓT).mpr hmix
    have hF : MLLProves (bucketF Ψ.numVars Ψ.clauses.length ::ₘ ΓF) := by
      have hmix := mllProves_mix_finset Finset.univ hne_fin
        (fun v : Fin Ψ.numVars ↦
          (((itemBaseAtoms Ψ v.1 (!(τ v))).map fun b ↦ MLLFormula.atom (.neg b)) : MLLSequent) +
            (chainPieces (itemBaseAtoms Ψ v.1 (!(τ v)))
              (chainBase Ψ.numVars Ψ.clauses.length v.1 (!(τ v))) : MLLSequent))
        (fun v _ ↦ mllProves_chain _ _ (by simp [itemBaseAtoms]))
      rw [Finset.sum_add_distrib] at hmix
      have hmap :
          (∑ v : Fin Ψ.numVars,
            (((itemBaseAtoms Ψ v.1 (!(τ v))).map fun b ↦ MLLFormula.atom (.neg b)) :
              MLLSequent)) =
          (((bucketFAtoms Ψ.numVars Ψ.clauses.length).map fun b ↦ MLLFormula.atom (.neg b)) :
            MLLSequent) := by
        have h1 : ∀ (L : List ℕ),
            (((L.map fun b ↦ MLLFormula.atom (.neg b)) : List MLLFormula) : MLLSequent) =
              ((L : Multiset ℕ).map fun b ↦ MLLFormula.atom (.neg b)) := fun _ ↦ rfl
        simp only [h1]
        rw [multiset_map_finset_sum, hbase_eq.2]
      rw [hmap] at hmix
      rw [bucketF]
      exact (mllProves_parFold_iff (by simp [bucketFAtoms]; omega) ΓF).mpr hmix
    have htens := MLLProves.tens hT hF
    have hsum_all :
        ΓT + ΓF =
          (((List.range (2 * Ψ.numVars)).flatMap fun s ↦
            chainPieces (itemBaseAtoms Ψ (s / 2) (decide (s % 2 = 0)))
              (chainBase Ψ.numVars Ψ.clauses.length (s / 2) (decide (s % 2 = 0))) :
            List MLLFormula) : MLLSequent) := by
      have hpair : ∀ (v : Fin Ψ.numVars),
          (chainPieces (itemBaseAtoms Ψ v.1 (τ v))
              (chainBase Ψ.numVars Ψ.clauses.length v.1 (τ v)) : MLLSequent) +
            (chainPieces (itemBaseAtoms Ψ v.1 (!(τ v)))
              (chainBase Ψ.numVars Ψ.clauses.length v.1 (!(τ v))) : MLLSequent) =
          (chainPieces (itemBaseAtoms Ψ v.1 true)
              (chainBase Ψ.numVars Ψ.clauses.length v.1 true) : MLLSequent) +
            (chainPieces (itemBaseAtoms Ψ v.1 false)
              (chainBase Ψ.numVars Ψ.clauses.length v.1 false) : MLLSequent) := by
        intro v; cases τ v <;> simp [add_comm]
      have h1 : ΓT + ΓF =
          ∑ v : Fin Ψ.numVars,
            ((chainPieces (itemBaseAtoms Ψ v.1 true)
                (chainBase Ψ.numVars Ψ.clauses.length v.1 true) : MLLSequent) +
              (chainPieces (itemBaseAtoms Ψ v.1 false)
                (chainBase Ψ.numVars Ψ.clauses.length v.1 false) : MLLSequent)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ hpair v
      rw [h1]
      have hflat : ∀ (k : ℕ) (f : ℕ → List MLLFormula),
          ((((List.range k).flatMap f : List MLLFormula) : MLLSequent)) =
            ∑ i ∈ Finset.range k, (f i : MLLSequent) := by
        intro k f
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            ← Multiset.coe_add, ih, Finset.sum_range_succ]
      rw [hflat, Fin.sum_univ_eq_sum_range (fun v ↦
        (chainPieces (itemBaseAtoms Ψ v true)
            (chainBase Ψ.numVars Ψ.clauses.length v true) : MLLSequent) +
          (chainPieces (itemBaseAtoms Ψ v false)
            (chainBase Ψ.numVars Ψ.clauses.length v false) : MLLSequent)),
        ← sum_range_two_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2k : (2 * k) / 2 = k ∧ (2 * k) % 2 = 0 := ⟨by omega, by omega⟩
      have h2k1 : (2 * k + 1) / 2 = k ∧ (2 * k + 1) % 2 = 1 := ⟨by omega, by omega⟩
      simp [h2k.1, h2k.2, h2k1.1, h2k1.2]
    rw [hsum_all] at htens
    apply MLLProves.par
    rw [Multiset.cons_swap, allLitItemsFormula]
    have hne_s : List.range (2 * Ψ.numVars) ≠ [] := by simp; omega
    have hne_ch : ∀ s ∈ List.range (2 * Ψ.numVars),
        chainPieces (itemBaseAtoms Ψ (s / 2) (decide (s % 2 = 0)))
          (chainBase Ψ.numVars Ψ.clauses.length (s / 2) (decide (s % 2 = 0))) ≠ [] := by
      intro s _
      simp [chainPieces, itemBaseAtoms]
    apply (mllProves_parFold_map_iff (List.range (2 * Ψ.numVars))
      (fun s ↦ chainPieces (itemBaseAtoms Ψ (s / 2) (decide (s % 2 = 0)))
        (chainBase Ψ.numVars Ψ.clauses.length (s / 2) (decide (s % 2 = 0))))
      hne_s hne_ch
      {.tens (bucketT Ψ.numVars Ψ.clauses.length) (bucketF Ψ.numVars Ψ.clauses.length)}).mpr
    simpa [add_comm] using htens

end

end Papers.arxiv_2012_01102
