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

public import Papers.arxiv_2012_01102.Part1_MLL
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.BinaryArith.PolyTime

/-!
# Canonical Binary Encodings of `Graph` and `MLLFormula` and Poly-Time Cograph Translation

Formalizes canonical injective binary encodings `encodeGraph` and `encodeMLLFormula` for finite
atom-labeled graphs and unit-free `MLL-` formulas, together with a complete Polish-preorder
characterization of `MLLFormula.toGraph` and the proof that `MLLFormula.toGraph` is computable in
polynomial time (`computableInPolyTime_mllToGraph`), using only standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic Computability

public section

/-! ### 1. Canonical Binary Encodings of `Graph` and `MLLFormula` -/

/-- Bijective encoding of literals `Atom` into `ℕ`: `pos k ↦ 2k`, `neg k ↦ 2k + 1`. -/
@[expose] public def atomToNat : Atom → ℕ
  | .pos k => 2 * k
  | .neg k => 2 * k + 1

public theorem atomToNat_def : atomToNat = fun
    | .pos k => 2 * k
    | .neg k => 2 * k + 1 := by
  funext x; cases x <;> rfl

@[simp] public theorem atomToNat_pos (k : ℕ) : atomToNat (.pos k) = 2 * k := rfl
@[simp] public theorem atomToNat_neg (k : ℕ) : atomToNat (.neg k) = 2 * k + 1 := rfl

/-- `atomToNat` is injective. -/
public theorem atomToNat_injective : Function.Injective atomToNat := by
  intro a b h
  cases a with
  | pos k =>
    cases b with
    | pos l =>
      simp only [atomToNat_pos] at h
      rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h]
    | neg l => simp only [atomToNat_pos, atomToNat_neg] at h; omega
  | neg k =>
    cases b with
    | pos l => simp only [atomToNat_neg, atomToNat_pos] at h; omega
    | neg l =>
      simp only [atomToNat_neg] at h
      rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj h)]

/-- Flattened natural-number list encoding of a finite atom-labeled graph `G`:
`[n, label(0), …, label(n-1), adj(0,0), …, adj(n-1,n-1)]`. -/
public noncomputable def graphToNatList (G : Graph) : List ℕ :=
  G.card ::
    (List.ofFn (fun i : Fin G.card ↦ atomToNat (G.label i))) ++
    (List.ofFn (fun p : Fin (G.card * G.card) ↦
      let _ := Classical.decRel G.graph.Adj
      if G.graph.Adj
          ⟨p.1 / G.card, Nat.div_lt_of_lt_mul p.2⟩
          ⟨p.1 % G.card, Nat.mod_lt p.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.2))⟩
      then 1 else 0))

public theorem graphToNatList_def (G : Graph) :
    graphToNatList G =
      G.card ::
        (List.ofFn (fun i : Fin G.card ↦ atomToNat (G.label i))) ++
        (List.ofFn (fun p : Fin (G.card * G.card) ↦
          let _ := Classical.decRel G.graph.Adj
          if G.graph.Adj
              ⟨p.1 / G.card, Nat.div_lt_of_lt_mul p.2⟩
              ⟨p.1 % G.card, Nat.mod_lt p.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.2))⟩
          then 1 else 0)) := by rfl

/-- Canonical faithful binary bit-string encoding of a finite atom-labeled graph `G`. -/
public noncomputable def encodeGraph (G : Graph) : List Bool :=
  Computability.encodeBinaryNatList (graphToNatList G)

public theorem encodeGraph_def (G : Graph) :
    encodeGraph G = Computability.encodeBinaryNatList (graphToNatList G) := by rfl

/-- `encodeGraph` is injective on `Graph`. -/
public theorem encodeGraph_injective : Function.Injective encodeGraph := by
  intro G₁ G₂ henc
  have hlist := Computability.encodeBinaryNatList_injective henc
  rcases G₁ with ⟨n₁, ⟨g₁, l₁⟩⟩; rcases G₂ with ⟨n₂, ⟨g₂, l₂⟩⟩
  simp only [graphToNatList_def, List.cons_append] at hlist
  have hn : n₁ = n₂ := (List.cons.inj hlist).1
  subst hn
  have hsplit := List.append_inj (List.cons.inj hlist).2 (by simp)
  have hl : l₁ = l₂ := by
    funext i
    have hi := congrArg (fun L : List ℕ ↦ L[i.1]?) hsplit.1
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
    exact atomToNat_injective hi
  have hg : g₁ = g₂ := by
    ext u v
    have hlt : u.1 * n₁ + v.1 < n₁ * n₁ := by
      calc u.1 * n₁ + v.1 < u.1 * n₁ + n₁ := Nat.add_lt_add_left v.2 _
        _ = (u.1 + 1) * n₁ := by rw [Nat.succ_mul]
        _ ≤ n₁ * n₁ := Nat.mul_le_mul_right n₁ u.2
    have hp := congrArg (fun L : List ℕ ↦ L[u.1 * n₁ + v.1]?) hsplit.2
    simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.some.injEq] at hp
    have hpos : 0 < n₁ := Nat.zero_lt_of_lt u.2
    have hu_eq : (⟨(u.1 * n₁ + v.1) / n₁, Nat.div_lt_of_lt_mul hlt⟩ : Fin n₁) = u :=
      Fin.ext (by
        change (u.1 * n₁ + v.1) / n₁ = u.1
        rw [mul_comm u.1 n₁, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, add_zero])
    have hv_eq : (⟨(u.1 * n₁ + v.1) % n₁,
        Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt))⟩ : Fin n₁) = v :=
      Fin.ext (by
        change (u.1 * n₁ + v.1) % n₁ = v.1
        rw [mul_comm u.1 n₁, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2])
    rw [hu_eq, hv_eq] at hp
    change (let _ := Classical.decRel g₁.Adj; if g₁.Adj u v then 1 else 0) =
      (let _ := Classical.decRel g₂.Adj; if g₂.Adj u v then 1 else 0) at hp
    by_cases h1 : g₁.Adj u v <;> by_cases h2 : g₂.Adj u v <;> simp_all
  subst hl; subst hg; rfl

/-- Prefix-free Polish natural-number list serialization of an `MLL-` formula:
`0` encodes `⅋`, `1` encodes `⊗`, and `atomToNat a + 2` encodes `.atom a`. -/
@[expose] public def mllFormulaToNatList : MLLFormula → List ℕ
  | .atom a => [atomToNat a + 2]
  | .par φ ψ => 0 :: (mllFormulaToNatList φ ++ mllFormulaToNatList ψ)
  | .tens φ ψ => 1 :: (mllFormulaToNatList φ ++ mllFormulaToNatList ψ)

public theorem mllFormulaToNatList_def : mllFormulaToNatList = fun
    | .atom a => [atomToNat a + 2]
    | .par φ ψ => 0 :: (mllFormulaToNatList φ ++ mllFormulaToNatList ψ)
    | .tens φ ψ => 1 :: (mllFormulaToNatList φ ++ mllFormulaToNatList ψ) := by
  funext x; cases x <;> rfl

/-- Canonical faithful binary bit-string encoding of a unit-free `MLL-` formula. -/
public def encodeMLLFormula (φ : MLLFormula) : List Bool :=
  Computability.encodeBinaryNatList (mllFormulaToNatList φ)

public theorem encodeMLLFormula_def (φ : MLLFormula) :
    encodeMLLFormula φ = Computability.encodeBinaryNatList (mllFormulaToNatList φ) := by rfl

private theorem mllFormulaToNatList_prefix_inj :
    ∀ {φ₁ φ₂ : MLLFormula} {r₁ r₂ : List ℕ},
      mllFormulaToNatList φ₁ ++ r₁ = mllFormulaToNatList φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
  intro φ₁
  induction φ₁ with
  | atom a =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | atom b =>
      simp only [mllFormulaToNatList, List.singleton_append, List.cons.injEq] at h
      exact ⟨congrArg MLLFormula.atom (atomToNat_injective (by omega)), h.2⟩
    | par _ _ => simp [mllFormulaToNatList] at h
    | tens _ _ => simp [mllFormulaToNatList] at h
  | par φ₁ ψ₁ ih₁ ih₂ =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | atom _ => simp [mllFormulaToNatList] at h
    | par φ₂ ψ₂ =>
      simp only [mllFormulaToNatList, List.cons_append, List.cons.injEq, List.append_assoc,
        true_and] at h
      obtain ⟨rfl, hr⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ hr
      exact ⟨rfl, rfl⟩
    | tens _ _ => simp [mllFormulaToNatList] at h
  | tens φ₁ ψ₁ ih₁ ih₂ =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | atom _ => simp [mllFormulaToNatList] at h
    | par _ _ => simp [mllFormulaToNatList] at h
    | tens φ₂ ψ₂ =>
      simp only [mllFormulaToNatList, List.cons_append, List.cons.injEq, List.append_assoc,
        true_and] at h
      obtain ⟨rfl, hr⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ hr
      exact ⟨rfl, rfl⟩

/-- `encodeMLLFormula` is injective on `MLLFormula`. -/
public theorem encodeMLLFormula_injective : Function.Injective encodeMLLFormula := by
  intro φ₁ φ₂ h
  have hL := Computability.encodeBinaryNatList_injective h
  exact (mllFormulaToNatList_prefix_inj (r₁ := []) (r₂ := []) (by simpa using hL)).1

/-! ### 2. Polish-Preorder Characterization of `MLLFormula.toGraph` -/

private def countNatPred (P : ℕ → Bool) (L : List ℕ) (r : ℕ) : ℕ :=
  ((List.range r).filter fun j ↦ P (L.getD j 0)).length

private def countLeaves (L : List ℕ) (r : ℕ) : ℕ :=
  countNatPred (fun x ↦ decide (2 ≤ x)) L r

private def countOps (L : List ℕ) (r : ℕ) : ℕ :=
  countNatPred (fun x ↦ decide (x < 2)) L r

private def inSubtreeB (L : List ℕ) (p q : ℕ) : Bool :=
  decide (p ≤ q) &&
    (List.range (q + 1)).all fun r ↦
      !(decide (p < r)) ||
        decide (countLeaves L r - countLeaves L p ≤ countOps L r - countOps L p)

private def leafPosOf (L : List ℕ) (i : ℕ) : ℕ :=
  ((List.range L.length).filter fun j ↦ decide (countLeaves L (j + 1) ≤ i)).length

private def polishAdjB (L : List ℕ) (u v : ℕ) : Bool :=
  let a := if u ≤ v then u else v
  let b := if u ≤ v then v else u
  let pa := leafPosOf L a
  let pb := leafPosOf L b
  decide (u ≠ v) &&
    (List.range pa).any fun p ↦
      decide (L.getD p 0 = 1) && inSubtreeB L p pb &&
        (List.range pa).all fun p' ↦ !(decide (p < p')) || !(inSubtreeB L p' pb)

private def polishGraphElem (L : List ℕ) (idx : ℕ) : ℕ :=
  let n := countLeaves L L.length
  if idx = 0 then n
  else if idx ≤ n then L.getD (leafPosOf L (idx - 1)) 0 - 2
  else
    let p := idx - (1 + n)
    if polishAdjB L (p / n) (p % n) then 1 else 0

private def polishToGraphNatList (L : List ℕ) : List ℕ :=
  let n := countLeaves L L.length
  (List.range (1 + n + n * n)).map (polishGraphElem L)

private lemma countNatPred_eq_filter_take (P : ℕ → Bool) (L : List ℕ) {r : ℕ} (hr : r ≤ L.length) :
    countNatPred P L r = ((L.take r).filter P).length := by
  induction r with
  | zero => simp [countNatPred]
  | succ r ih =>
    have hlt : r < L.length := by omega
    rw [countNatPred, List.range_succ, List.filter_append, List.length_append,
      List.take_succ_eq_append_getElem hlt, List.filter_append, List.length_append,
      ← countNatPred, ih (by omega)]
    simp only [List.filter, List.getD_eq_getElem (hn := hlt)]
    cases P L[r] <;> rfl

private lemma countNatPred_append_left (P : ℕ → Bool) (A B : List ℕ) {r : ℕ} (hr : r ≤ A.length) :
    countNatPred P (A ++ B) r = countNatPred P A r := by
  rw [countNatPred_eq_filter_take P (A ++ B) (by simp; omega),
    countNatPred_eq_filter_take P A hr, List.take_append_of_le_length hr]

private lemma countNatPred_append_right (P : ℕ → Bool) (A B : List ℕ) {r : ℕ} (hr : r ≤ B.length) :
    countNatPred P (A ++ B) (A.length + r) = countNatPred P A A.length + countNatPred P B r := by
  rw [countNatPred_eq_filter_take P (A ++ B) (by simp; omega),
    countNatPred_eq_filter_take P A le_rfl, countNatPred_eq_filter_take P B hr,
    List.take_append, List.take_of_length_le (Nat.le_add_right A.length r), List.take_length,
    show A.length + r - A.length = r by omega, List.filter_append, List.length_append]

private lemma countLeaves_mll (φ : MLLFormula) :
    countLeaves (mllFormulaToNatList φ) (mllFormulaToNatList φ).length = φ.toGraph.card := by
  induction φ with
  | atom a =>
    rw [countLeaves, countNatPred_eq_filter_take _ _ le_rfl]
    simp only [mllFormulaToNatList, List.length_cons, List.length_nil]
    rfl
  | par φ ψ ih₁ ih₂ =>
    have hL : mllFormulaToNatList (.par φ ψ) =
        [0] ++ (mllFormulaToNatList φ ++ mllFormulaToNatList ψ) := rfl
    rw [hL, List.length_append, countLeaves, countNatPred_append_right _ [0] _ le_rfl]
    have h0 : countNatPred (fun x ↦ decide (2 ≤ x)) [0] 1 = 0 := by simp [countNatPred]
    rw [List.length_singleton, h0, zero_add, List.length_append,
      countNatPred_append_right _ (mllFormulaToNatList φ) (mllFormulaToNatList ψ) le_rfl]
    change countLeaves (mllFormulaToNatList φ) (mllFormulaToNatList φ).length +
        countLeaves (mllFormulaToNatList ψ) (mllFormulaToNatList ψ).length =
      φ.toGraph.card + ψ.toGraph.card
    exact congrArg₂ (· + ·) ih₁ ih₂
  | tens φ ψ ih₁ ih₂ =>
    have hL : mllFormulaToNatList (.tens φ ψ) =
        [1] ++ (mllFormulaToNatList φ ++ mllFormulaToNatList ψ) := rfl
    rw [hL, List.length_append, countLeaves, countNatPred_append_right _ [1] _ le_rfl]
    have h1 : countNatPred (fun x ↦ decide (2 ≤ x)) [1] 1 = 0 := by simp [countNatPred]
    rw [List.length_singleton, h1, zero_add, List.length_append,
      countNatPred_append_right _ (mllFormulaToNatList φ) (mllFormulaToNatList ψ) le_rfl]
    change countLeaves (mllFormulaToNatList φ) (mllFormulaToNatList φ).length +
        countLeaves (mllFormulaToNatList ψ) (mllFormulaToNatList ψ).length =
      φ.toGraph.card + ψ.toGraph.card
    exact congrArg₂ (· + ·) ih₁ ih₂

private lemma countLeaves_eq_countOps_add_one (φ : MLLFormula) :
    let L := mllFormulaToNatList φ
    countLeaves L L.length = countOps L L.length + 1 ∧
    ∀ r, 1 ≤ r → r < L.length → countLeaves L r ≤ countOps L r := by
  induction φ with
  | atom a =>
    constructor
    · rw [countLeaves, countOps, countNatPred_eq_filter_take _ _ le_rfl,
        countNatPred_eq_filter_take _ _ le_rfl]
      simp [mllFormulaToNatList]
    · intro r hr hlt; simp [mllFormulaToNatList] at hlt; omega
  | par φ ψ ih₁ ih₂ =>
    set L₁ := mllFormulaToNatList φ; set L₂ := mllFormulaToNatList ψ
    have hL : mllFormulaToNatList (.par φ ψ) = [0] ++ (L₁ ++ L₂) := rfl
    have h0L : countLeaves [0] 1 = 0 := by simp [countLeaves, countNatPred]
    have h0O : countOps [0] 1 = 1 := by simp [countOps, countNatPred]
    constructor
    · rw [hL, List.length_append,
        countLeaves, countNatPred_append_right _ [0] (L₁ ++ L₂) le_rfl,
        countOps, countNatPred_append_right _ [0] (L₁ ++ L₂) le_rfl,
        List.length_append,
        countNatPred_append_right _ L₁ L₂ le_rfl,
        countNatPred_append_right _ L₁ L₂ le_rfl]
      change countLeaves [0] 1 + (countLeaves L₁ L₁.length + countLeaves L₂ L₂.length) =
        countOps [0] 1 + (countOps L₁ L₁.length + countOps L₂ L₂.length) + 1
      omega
    · intro r hr hlt
      rw [hL] at hlt ⊢
      obtain ⟨r', rfl⟩ : ∃ r', r = [0].length + r' := ⟨r - 1, by simp; omega⟩
      have hr' : r' < L₁.length + L₂.length := by simp at hlt; omega
      rw [countLeaves, countNatPred_append_right _ [0] (L₁ ++ L₂) (by simp; omega)]
      rw [countOps, countNatPred_append_right _ [0] (L₁ ++ L₂) (by simp; omega)]
      change countLeaves [0] 1 + countLeaves (L₁ ++ L₂) r' ≤
        countOps [0] 1 + countOps (L₁ ++ L₂) r'
      rw [h0L, h0O]
      by_cases h1 : r' < L₁.length
      · rw [countLeaves, countNatPred_append_left _ L₁ L₂ (by omega),
          countOps, countNatPred_append_left _ L₁ L₂ (by omega)]
        change 0 + countLeaves L₁ r' ≤ 1 + countOps L₁ r'
        rcases eq_or_ne r' 0 with rfl | hr'0
        · simp [countLeaves, countOps, countNatPred]
        · have := ih₁.2 r' (by omega) h1; omega
      · obtain ⟨s, rfl⟩ : ∃ s, r' = L₁.length + s := ⟨r' - L₁.length, by omega⟩
        rw [countLeaves, countNatPred_append_right _ L₁ L₂ (by omega),
          countOps, countNatPred_append_right _ L₁ L₂ (by omega)]
        change 0 + (countLeaves L₁ L₁.length + countLeaves L₂ s) ≤
          1 + (countOps L₁ L₁.length + countOps L₂ s)
        rcases eq_or_ne s 0 with rfl | hs0
        · rw [show countLeaves L₂ 0 = 0 from rfl, show countOps L₂ 0 = 0 from rfl]; omega
        · have := ih₂.2 s (by omega) (by omega); omega
  | tens φ ψ ih₁ ih₂ =>
    set L₁ := mllFormulaToNatList φ; set L₂ := mllFormulaToNatList ψ
    have hL : mllFormulaToNatList (.tens φ ψ) = [1] ++ (L₁ ++ L₂) := rfl
    have h1L : countLeaves [1] 1 = 0 := by simp [countLeaves, countNatPred]
    have h1O : countOps [1] 1 = 1 := by simp [countOps, countNatPred]
    constructor
    · rw [hL, List.length_append,
        countLeaves, countNatPred_append_right _ [1] (L₁ ++ L₂) le_rfl,
        countOps, countNatPred_append_right _ [1] (L₁ ++ L₂) le_rfl,
        List.length_append,
        countNatPred_append_right _ L₁ L₂ le_rfl,
        countNatPred_append_right _ L₁ L₂ le_rfl]
      change countLeaves [1] 1 + (countLeaves L₁ L₁.length + countLeaves L₂ L₂.length) =
        countOps [1] 1 + (countOps L₁ L₁.length + countOps L₂ L₂.length) + 1
      omega
    · intro r hr hlt
      rw [hL] at hlt ⊢
      obtain ⟨r', rfl⟩ : ∃ r', r = [1].length + r' := ⟨r - 1, by simp; omega⟩
      have hr' : r' < L₁.length + L₂.length := by simp at hlt; omega
      rw [countLeaves, countNatPred_append_right _ [1] (L₁ ++ L₂) (by simp; omega)]
      rw [countOps, countNatPred_append_right _ [1] (L₁ ++ L₂) (by simp; omega)]
      change countLeaves [1] 1 + countLeaves (L₁ ++ L₂) r' ≤
        countOps [1] 1 + countOps (L₁ ++ L₂) r'
      rw [h1L, h1O]
      by_cases h1 : r' < L₁.length
      · rw [countLeaves, countNatPred_append_left _ L₁ L₂ (by omega),
          countOps, countNatPred_append_left _ L₁ L₂ (by omega)]
        change 0 + countLeaves L₁ r' ≤ 1 + countOps L₁ r'
        rcases eq_or_ne r' 0 with rfl | hr'0
        · simp [countLeaves, countOps, countNatPred]
        · have := ih₁.2 r' (by omega) h1; omega
      · obtain ⟨s, rfl⟩ : ∃ s, r' = L₁.length + s := ⟨r' - L₁.length, by omega⟩
        rw [countLeaves, countNatPred_append_right _ L₁ L₂ (by omega),
          countOps, countNatPred_append_right _ L₁ L₂ (by omega)]
        change 0 + (countLeaves L₁ L₁.length + countLeaves L₂ s) ≤
          1 + (countOps L₁ L₁.length + countOps L₂ s)
        rcases eq_or_ne s 0 with rfl | hs0
        · rw [show countLeaves L₂ 0 = 0 from rfl, show countOps L₂ 0 = 0 from rfl]; omega
        · have := ih₂.2 s (by omega) (by omega); omega

private lemma inSubtreeB_of_subformula (pre suf : List ℕ) (φ : MLLFormula) (q : ℕ)
    (hq : q < (pre ++ mllFormulaToNatList φ ++ suf).length) :
    inSubtreeB (pre ++ mllFormulaToNatList φ ++ suf) pre.length q = true ↔
      pre.length ≤ q ∧ q < pre.length + (mllFormulaToNatList φ).length := by
  set L := pre ++ mllFormulaToNatList φ ++ suf
  have hsub : ∀ {r}, r ≤ (mllFormulaToNatList φ).length →
      countLeaves L (pre.length + r) - countLeaves L pre.length =
        countLeaves (mllFormulaToNatList φ) r ∧
      countOps L (pre.length + r) - countOps L pre.length =
        countOps (mllFormulaToNatList φ) r := by
    intro r hr
    have hL' : L = pre ++ (mllFormulaToNatList φ ++ suf) := by simp [L, List.append_assoc]
    simp only [hL', countLeaves, countOps]
    rw [countNatPred_append_right _ pre _ (by simp; omega),
      countNatPred_append_left _ pre _ le_rfl,
      countNatPred_append_left _ (mllFormulaToNatList φ) suf hr,
      countNatPred_append_right _ pre _ (by simp; omega),
      countNatPred_append_left _ pre _ le_rfl,
      countNatPred_append_left _ (mllFormulaToNatList φ) suf hr]
    exact ⟨Nat.add_sub_cancel_left _ _, Nat.add_sub_cancel_left _ _⟩
  simp only [inSubtreeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  have hφ := countLeaves_eq_countOps_add_one φ
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨hle, ?_⟩
    by_contra hge
    have hlen_pos : 0 < (mllFormulaToNatList φ).length := by
      cases φ <;> simp [mllFormulaToNatList]
    have h1 := hall (pre.length + (mllFormulaToNatList φ).length) (by omega)
    rcases h1 with hle' | hcmp
    · omega
    · obtain ⟨hA, hB⟩ := hsub le_rfl
      rw [hA, hB] at hcmp; omega
  · rintro ⟨hle, hlt⟩
    refine ⟨hle, fun r hr ↦ ?_⟩
    by_cases hpr : pre.length < r
    · right
      obtain ⟨s, rfl⟩ : ∃ s, r = pre.length + s := ⟨r - pre.length, by omega⟩
      obtain ⟨hA, hB⟩ := hsub (r := s) (by omega)
      rw [hA, hB]
      exact hφ.2 s (by omega) (by omega)
    · exact Or.inl (Nat.le_of_not_lt hpr)

private lemma exists_subformula_at (φ : MLLFormula) :
    ∀ (pre suf : List ℕ) (p : ℕ),
      pre.length ≤ p → p < pre.length + (mllFormulaToNatList φ).length →
      ∃ (ψ : MLLFormula) (pre' suf' : List ℕ),
        pre ++ mllFormulaToNatList φ ++ suf = pre' ++ mllFormulaToNatList ψ ++ suf' ∧
        pre'.length = p ∧
        p + (mllFormulaToNatList ψ).length ≤ pre.length + (mllFormulaToNatList φ).length := by
  induction φ with
  | atom a =>
    intro pre suf p hp1 hp2
    simp only [mllFormulaToNatList, List.length_singleton] at hp2 ⊢
    exact ⟨.atom a, pre, suf, rfl, by omega, by simp [mllFormulaToNatList]; omega⟩
  | par φ ψ ih₁ ih₂ =>
    intro pre suf p hp1 hp2
    rcases eq_or_lt_of_le hp1 with rfl | hgt
    · exact ⟨.par φ ψ, pre, suf, rfl, rfl, le_rfl⟩
    · simp only [mllFormulaToNatList, List.length_cons, List.length_append] at hp2
      by_cases h1 : p < pre.length + 1 + (mllFormulaToNatList φ).length
      · obtain ⟨χ, pre', suf', hEq, hlen, hbd⟩ :=
          ih₁ (pre ++ [0]) (mllFormulaToNatList ψ ++ suf) p (by simp; omega) (by simp; omega)
        refine ⟨χ, pre', suf', ?_, hlen, ?_⟩
        · simpa [mllFormulaToNatList, List.append_assoc] using hEq
        · simp only [List.length_append, List.length_singleton] at hbd
          simp only [mllFormulaToNatList, List.length_cons, List.length_append]; omega
      · obtain ⟨χ, pre', suf', hEq, hlen, hbd⟩ :=
          ih₂ (pre ++ [0] ++ mllFormulaToNatList φ) suf p (by simp; omega) (by simp; omega)
        refine ⟨χ, pre', suf', ?_, hlen, ?_⟩
        · simpa [mllFormulaToNatList, List.append_assoc] using hEq
        · simp only [List.length_append, List.length_singleton] at hbd
          simp only [mllFormulaToNatList, List.length_cons, List.length_append]; omega
  | tens φ ψ ih₁ ih₂ =>
    intro pre suf p hp1 hp2
    rcases eq_or_lt_of_le hp1 with rfl | hgt
    · exact ⟨.tens φ ψ, pre, suf, rfl, rfl, le_rfl⟩
    · simp only [mllFormulaToNatList, List.length_cons, List.length_append] at hp2
      by_cases h1 : p < pre.length + 1 + (mllFormulaToNatList φ).length
      · obtain ⟨χ, pre', suf', hEq, hlen, hbd⟩ :=
          ih₁ (pre ++ [1]) (mllFormulaToNatList ψ ++ suf) p (by simp; omega) (by simp; omega)
        refine ⟨χ, pre', suf', ?_, hlen, ?_⟩
        · simpa [mllFormulaToNatList, List.append_assoc] using hEq
        · simp only [List.length_append, List.length_singleton] at hbd
          simp only [mllFormulaToNatList, List.length_cons, List.length_append]; omega
      · obtain ⟨χ, pre', suf', hEq, hlen, hbd⟩ :=
          ih₂ (pre ++ [1] ++ mllFormulaToNatList φ) suf p (by simp; omega) (by simp; omega)
        refine ⟨χ, pre', suf', ?_, hlen, ?_⟩
        · simpa [mllFormulaToNatList, List.append_assoc] using hEq
        · simp only [List.length_append, List.length_singleton] at hbd
          simp only [mllFormulaToNatList, List.length_cons, List.length_append]; omega

private lemma inSubtreeB_false_of_inside_left (pre suf : List ℕ) (φ : MLLFormula) {p q : ℕ}
    (hp1 : pre.length ≤ p) (hp2 : p < pre.length + (mllFormulaToNatList φ).length)
    (hq1 : pre.length + (mllFormulaToNatList φ).length ≤ q)
    (hq2 : q < (pre ++ mllFormulaToNatList φ ++ suf).length) :
    inSubtreeB (pre ++ mllFormulaToNatList φ ++ suf) p q = false := by
  obtain ⟨ψ, pre', suf', hEq, hlen, hbd⟩ := exists_subformula_at φ pre suf p hp1 hp2
  cases hb : inSubtreeB (pre ++ mllFormulaToNatList φ ++ suf) p q
  · rfl
  · exfalso
    rw [hEq, ← hlen] at hb
    have hq' : q < (pre' ++ mllFormulaToNatList ψ ++ suf').length := by rw [← hEq]; exact hq2
    have hsub := (inSubtreeB_of_subformula pre' suf' ψ q hq').mp hb
    omega

private lemma polishAdjB_symm (L : List ℕ) (u v : ℕ) :
    polishAdjB L u v = polishAdjB L v u := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have h1 : u ≤ v := Nat.le_of_lt hlt
    have h2 : ¬ v ≤ u := Nat.not_le.mpr hlt
    have h3 : u ≠ v := Nat.ne_of_lt hlt
    have h4 : v ≠ u := h3.symm
    simp [polishAdjB, h1, h2, h3, h4]
  · simp [polishAdjB]
  · have h1 : ¬ u ≤ v := Nat.not_le.mpr hgt
    have h2 : v ≤ u := Nat.le_of_lt hgt
    have h3 : u ≠ v := Nat.ne_of_gt hgt
    have h4 : v ≠ u := h3.symm
    simp [polishAdjB, h1, h2, h3, h4]

private lemma countLeaves_succ (L : List ℕ) (m : ℕ) :
    countLeaves L (m + 1) = countLeaves L m + if 2 ≤ L.getD m 0 then 1 else 0 := by
  simp only [countLeaves, countNatPred, List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases h : 2 ≤ L.getD m 0
  · simp only [List.filter, h, decide_true, List.length_singleton, ↓reduceIte]
  · simp only [List.filter, h, decide_false, List.length_nil, ↓reduceIte]

private lemma countLeaves_mono (L : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    countLeaves L a ≤ countLeaves L b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one, countLeaves_succ]; omega

private lemma leafPosOf_spec (L : List ℕ) {i : ℕ} (hi : i < countLeaves L L.length) :
    leafPosOf L i < L.length ∧
    2 ≤ L.getD (leafPosOf L i) 0 ∧
    countLeaves L (leafPosOf L i) = i := by
  have hpre : ∀ k ≤ L.length,
      (∀ j < k, countLeaves L (j + 1) ≤ i) →
      (∀ j, k ≤ j → j < L.length → i < countLeaves L (j + 1)) →
      leafPosOf L i = k := by
    intro k hk hlt hge
    have hsplit : List.range L.length =
        List.range k ++ (List.range (L.length - k)).map (k + ·) := by
      refine List.ext_getElem (by simp; omega) fun t ht _ ↦ ?_
      by_cases htk : t < k
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [leafPosOf, hsplit, List.filter_append, List.length_append]
    have hf1 : ((List.range k).filter fun j ↦ decide (countLeaves L (j + 1) ≤ i)) =
        List.range k := by
      rw [List.filter_eq_self]; intro j hj; simp [hlt j (List.mem_range.mp hj)]
    have hf2 : (((List.range (L.length - k)).map (k + ·)).filter fun j ↦
        decide (countLeaves L (j + 1) ≤ i)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
      have := hge (k + t) (by omega) (by have := List.mem_range.mp ht; omega)
      simp; omega
    rw [hf1, hf2, List.length_range, List.length_nil, add_zero]
  have hex : ∃ k < L.length, i < countLeaves L (k + 1) := by
    cases hL : L.length with
    | zero => simp [countLeaves, countNatPred, hL] at hi
    | succ n => exact ⟨n, by omega, by simpa [hL] using hi⟩
  let k := Nat.find hex
  have hk_spec : k < L.length ∧ i < countLeaves L (k + 1) := Nat.find_spec hex
  have hk_min : ∀ j < k, countLeaves L (j + 1) ≤ i := fun j hj ↦ by
    have := Nat.find_min hex hj
    by_contra h; exact this ⟨by omega, by omega⟩
  have hk_ge : ∀ j, k ≤ j → j < L.length → i < countLeaves L (j + 1) := fun j hkj _ ↦
    lt_of_lt_of_le hk_spec.2 (countLeaves_mono L (by omega))
  have hpos : leafPosOf L i = k := hpre k (by omega) hk_min hk_ge
  rw [hpos]
  have hck : countLeaves L k ≤ i := by
    cases hk0 : k with
    | zero => simp [countLeaves, countNatPred]
    | succ k' => exact hk_min k' (by omega)
  have hsk := countLeaves_succ L k
  refine ⟨hk_spec.1, ?_, ?_⟩
  · by_contra hlt2; simp only [hlt2, ↓reduceIte] at hsk; omega
  · by_cases h2 : 2 ≤ L.getD k 0 <;> simp only [h2, ↓reduceIte] at hsk <;> omega

private lemma leafPosOf_unique {L : List ℕ} {pos : ℕ} (hpos : pos < L.length)
    (hleaf : 2 ≤ L.getD pos 0) :
    leafPosOf L (countLeaves L pos) = pos := by
  have hi : countLeaves L pos < countLeaves L L.length := by
    have hstep : countLeaves L (pos + 1) = countLeaves L pos + 1 := by
      rw [countLeaves_succ]; simp only [hleaf, ↓reduceIte]
    have := countLeaves_mono L (a := pos + 1) (b := L.length) hpos
    omega
  obtain ⟨hlt, hl2, hcnt⟩ := leafPosOf_spec L hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have hs : countLeaves L (leafPosOf L (countLeaves L pos) + 1) = countLeaves L pos + 1 := by
      rw [countLeaves_succ, hcnt]; simp only [hl2, ↓reduceIte]
    have := countLeaves_mono L (a := leafPosOf L (countLeaves L pos) + 1) (b := pos) h1
    omega
  · have hs : countLeaves L (pos + 1) = countLeaves L pos + 1 := by
      rw [countLeaves_succ]; simp only [hleaf, ↓reduceIte]
    have := countLeaves_mono L (a := pos + 1) (b := leafPosOf L (countLeaves L pos)) h2
    omega

private lemma mllToGraph_polish_char (φ : MLLFormula) :
    ∀ (pre suf : List ℕ),
      let L := pre ++ mllFormulaToNatList φ ++ suf
      let off := countLeaves pre pre.length
      (∀ i : Fin φ.toGraph.card,
        pre.length ≤ leafPosOf L (off + i.1) ∧
        leafPosOf L (off + i.1) < pre.length + (mllFormulaToNatList φ).length ∧
        L.getD (leafPosOf L (off + i.1)) 0 = atomToNat (φ.toGraph.label i) + 2) ∧
      (∀ u v : Fin φ.toGraph.card,
        φ.toGraph.graph.Adj u v ↔ polishAdjB L (off + u.1) (off + v.1) = true) := by
  induction φ with
  | atom a =>
    intro pre suf
    set L := pre ++ [atomToNat a + 2] ++ suf
    set off := countLeaves pre pre.length
    have hLget : L.getD pre.length 0 = atomToNat a + 2 := by
      rw [List.getD_eq_getElem (hn := by simp [L])]; simp [L]
    have hcnt : countLeaves L pre.length = off := by
      rw [show L = pre ++ ([atomToNat a + 2] ++ suf) by simp [L, List.append_assoc],
        countLeaves, countNatPred_append_left _ pre _ le_rfl]
      rfl
    have hpos0 : leafPosOf L off = pre.length := by
      rw [← hcnt]
      exact leafPosOf_unique (by simp [L]) (by rw [hLget]; omega)
    refine ⟨fun i ↦ ?_, fun u v ↦ ?_⟩
    · have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
      change pre.length ≤ leafPosOf L (off + i.1) ∧
        leafPosOf L (off + i.1) < pre.length + 1 ∧
        L.getD (leafPosOf L (off + i.1)) 0 = atomToNat ((atomGraph a).label i) + 2
      rw [hi, add_zero, hpos0, hLget]
      exact ⟨le_rfl, Nat.lt_succ_self _, rfl⟩
    · have hu : u.1 = 0 := Nat.lt_one_iff.mp u.2
      have hv : v.1 = 0 := Nat.lt_one_iff.mp v.2
      simp only [hu, hv, polishAdjB, le_refl, ↓reduceIte, ne_eq, not_true_eq_false,
        decide_false, Bool.false_and, Bool.false_eq_true, iff_false]
      exact fun h ↦ by cases h
  | par φ ψ ih₁ ih₂ =>
    intro pre suf
    set L₁ := mllFormulaToNatList φ with hL1_eq
    set L₂ := mllFormulaToNatList ψ with hL2_eq
    set L := pre ++ (0 :: (L₁ ++ L₂)) ++ suf
    have hL1 : L = (pre ++ [0]) ++ L₁ ++ (L₂ ++ suf) := by simp [L, List.append_assoc]
    have hL2 : L = (pre ++ [0] ++ L₁) ++ L₂ ++ suf := by simp [L, List.append_assoc]
    have h0L : countLeaves [0] 1 = 0 := by simp [countLeaves, countNatPred]
    have hoff1 : countLeaves (pre ++ [0]) (pre ++ [0]).length = countLeaves pre pre.length := by
      rw [List.length_append, countLeaves, countNatPred_append_right _ pre [0] le_rfl]
      change countLeaves pre pre.length + countLeaves [0] 1 = _
      rw [h0L, add_zero]
    have hoff2 : countLeaves (pre ++ [0] ++ L₁) (pre ++ [0] ++ L₁).length =
        countLeaves pre pre.length + φ.toGraph.card := by
      rw [List.length_append, countLeaves, countNatPred_append_right _ (pre ++ [0]) L₁ le_rfl]
      change countLeaves (pre ++ [0]) (pre ++ [0]).length + countLeaves L₁ L₁.length = _
      rw [hoff1, countLeaves_mll]
    have h1 := ih₁ (pre ++ [0]) (L₂ ++ suf); rw [← hL1, hoff1] at h1
    have h2 := ih₂ (pre ++ [0] ++ L₁) suf; rw [← hL2, hoff2] at h2
    have hparLbl : ∀ i : Fin (φ.toGraph.card + ψ.toGraph.card),
        (parGraph φ.toGraph ψ.toGraph).label i =
          match finSumFinEquiv.symm i with
          | .inl x => φ.toGraph.label x
          | .inr y => ψ.toGraph.label y := by
      intro i
      have := (SimpleGraph.FinVertexLabeledGraph.parIso φ.toGraph ψ.toGraph).map_label i
      rw [SimpleGraph.FinVertexLabeledGraph.parIso_apply] at this
      change (SimpleGraph.FinVertexLabeledGraph.par φ.toGraph ψ.toGraph).toLabeledGraph.label i = _
      rw [← this, SimpleGraph.LabeledGraph.par_label]
      cases finSumFinEquiv.symm i <;> rfl
    have hparAdj : ∀ u v : Fin (φ.toGraph.card + ψ.toGraph.card),
        (parGraph φ.toGraph ψ.toGraph).graph.Adj u v ↔
          match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
          | .inl x, .inl y => φ.toGraph.graph.Adj x y
          | .inr x, .inr y => ψ.toGraph.graph.Adj x y
          | _, _ => False := by
      intro u v
      have := (SimpleGraph.FinVertexLabeledGraph.parIso φ.toGraph
        ψ.toGraph).toSimpleGraphIso.map_adj_iff (v := u) (w := v)
      rw [SimpleGraph.FinVertexLabeledGraph.parIso_apply,
        SimpleGraph.FinVertexLabeledGraph.parIso_apply] at this
      rw [← this, SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj]
      cases finSumFinEquiv.symm u <;> cases finSumFinEquiv.symm v <;> rfl
    have hLget0 : L.getD pre.length 0 = 0 := by
      rw [List.getD_eq_getElem (hn := by simp [L])]; simp [L]
    have hcross : ∀ (x : Fin φ.toGraph.card) (y : Fin ψ.toGraph.card),
        polishAdjB L (countLeaves pre pre.length + x.1)
          (countLeaves pre pre.length + (φ.toGraph.card + y.1)) = false := by
      intro x y
      obtain ⟨hx1, hx2, _⟩ := h1.1 x; obtain ⟨hy1, hy2, _⟩ := h2.1 y
      simp only [List.length_append, List.length_singleton, add_assoc] at hx1 hx2 hy1 hy2
      have hle_uv : countLeaves pre pre.length + x.1 ≤
          countLeaves pre pre.length + (φ.toGraph.card + y.1) := by omega
      cases hpb : polishAdjB L (countLeaves pre pre.length + x.1)
          (countLeaves pre pre.length + (φ.toGraph.card + y.1))
      · rfl
      · exfalso
        simp only [polishAdjB, hle_uv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          List.any_eq_true, List.mem_range, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hpb
        obtain ⟨_, p, hp, ⟨⟨hp1, hpSub⟩, hmax⟩⟩ := hpb
        rcases lt_trichotomy p pre.length with hlt | rfl | hgt
        · have hsub0 := (inSubtreeB_of_subformula pre suf (.par φ ψ)
            (leafPosOf L (countLeaves pre pre.length + (φ.toGraph.card + y.1)))
            (by simp only [mllFormulaToNatList, ← hL1_eq, ← hL2_eq, List.length_append,
                  List.length_cons]
                omega)).mpr
            ⟨by omega, by
              simp only [mllFormulaToNatList, ← hL1_eq, ← hL2_eq, List.length_cons,
                List.length_append]
              omega⟩
          rcases hmax pre.length (by omega) with hle | hns
          · omega
          · change inSubtreeB L pre.length
              (leafPosOf L (countLeaves pre pre.length + (φ.toGraph.card + y.1))) = true at hsub0
            rw [hsub0] at hns; exact absurd hns (by simp)
        · rw [hLget0] at hp1; omega
        · have hf := inSubtreeB_false_of_inside_left (pre ++ [0]) (L₂ ++ suf) φ
            (p := p) (q := leafPosOf L (countLeaves pre pre.length + (φ.toGraph.card + y.1)))
            (by simp; omega)
            (by simp only [List.length_append, List.length_singleton, ← hL1_eq]; omega)
            (by simp only [List.length_append, List.length_singleton, ← hL1_eq]; omega)
            (by simp only [← hL1_eq, List.length_append, List.length_singleton]; omega)
          rw [← hL1_eq, ← hL1] at hf
          rw [hf] at hpSub; exact absurd hpSub (by simp)
    refine ⟨fun i ↦ ?_, fun u v ↦ ?_⟩
    · let i' : Fin (φ.toGraph.card + ψ.toGraph.card) := i
      change pre.length ≤ leafPosOf L (countLeaves pre pre.length + i'.1) ∧
        leafPosOf L (countLeaves pre pre.length + i'.1) <
          pre.length + (mllFormulaToNatList (.par φ ψ)).length ∧
        L.getD (leafPosOf L (countLeaves pre pre.length + i'.1)) 0 =
          atomToNat ((parGraph φ.toGraph ψ.toGraph).label i') + 2
      rw [hparLbl i']
      cases hi : finSumFinEquiv.symm i' with
      | inl x =>
        have hval : i'.1 = x.1 := by
          have := (Equiv.symm_apply_eq finSumFinEquiv).mp hi; rw [this]; simp
        obtain ⟨ha, hb, hc⟩ := h1.1 x
        simp only [List.length_append, List.length_singleton] at ha hb
        rw [hval]
        exact ⟨by omega,
          by simp only [mllFormulaToNatList, ← hL1_eq, ← hL2_eq, List.length_cons,
               List.length_append]; omega,
          hc⟩
      | inr y =>
        have hval : i'.1 = φ.toGraph.card + y.1 := by
          have := (Equiv.symm_apply_eq finSumFinEquiv).mp hi; rw [this]; simp
        obtain ⟨ha, hb, hc⟩ := h2.1 y
        simp only [List.length_append, List.length_singleton] at ha hb
        rw [hval, ← add_assoc]
        exact ⟨by omega,
          by simp only [mllFormulaToNatList, ← hL1_eq, ← hL2_eq, List.length_cons,
               List.length_append]; omega,
          hc⟩
    · let u' : Fin (φ.toGraph.card + ψ.toGraph.card) := u
      let v' : Fin (φ.toGraph.card + ψ.toGraph.card) := v
      change (parGraph φ.toGraph ψ.toGraph).graph.Adj u' v' ↔
        polishAdjB L (countLeaves pre pre.length + u'.1) (countLeaves pre pre.length + v'.1) = true
      rw [hparAdj u' v']
      cases hu : finSumFinEquiv.symm u' with
      | inl x =>
        have hxu : u'.1 = x.1 := by
          have := (Equiv.symm_apply_eq finSumFinEquiv).mp hu; rw [this]; simp
        cases hv : finSumFinEquiv.symm v' with
        | inl y =>
          have hyv : v'.1 = y.1 := by
            have := (Equiv.symm_apply_eq finSumFinEquiv).mp hv; rw [this]; simp
          rw [hxu, hyv]; exact h1.2 x y
        | inr y =>
          have hyv : v'.1 = φ.toGraph.card + y.1 := by
            have := (Equiv.symm_apply_eq finSumFinEquiv).mp hv; rw [this]; simp
          rw [hxu, hyv, hcross x y]; simp
      | inr x =>
        have hxu : u'.1 = φ.toGraph.card + x.1 := by
          have := (Equiv.symm_apply_eq finSumFinEquiv).mp hu; rw [this]; simp
        cases hv : finSumFinEquiv.symm v' with
        | inl y =>
          have hyv : v'.1 = y.1 := by
            have := (Equiv.symm_apply_eq finSumFinEquiv).mp hv; rw [this]; simp
          rw [hxu, hyv, polishAdjB_symm, hcross y x]; simp
        | inr y =>
          have hyv : v'.1 = φ.toGraph.card + y.1 := by
            have := (Equiv.symm_apply_eq finSumFinEquiv).mp hv; rw [this]; simp
          rw [hxu, hyv, ← add_assoc, ← add_assoc]; exact h2.2 x y
  | tens φ ψ ih₁ ih₂ =>
    intro pre suf
    set L₁ := mllFormulaToNatList φ with hL1_eq
    set L₂ := mllFormulaToNatList ψ with hL2_eq
    set L := pre ++ (1 :: (L₁ ++ L₂)) ++ suf
    have hL1 : L = (pre ++ [1]) ++ L₁ ++ (L₂ ++ suf) := by simp [L, List.append_assoc]
    have hL2 : L = (pre ++ [1] ++ L₁) ++ L₂ ++ suf := by simp [L, List.append_assoc]
    have h1L : countLeaves [1] 1 = 0 := by simp [countLeaves, countNatPred]
    have hoff1 : countLeaves (pre ++ [1]) (pre ++ [1]).length = countLeaves pre pre.length := by
      rw [List.length_append, countLeaves, countNatPred_append_right _ pre [1] le_rfl]
      change countLeaves pre pre.length + countLeaves [1] 1 = _
      rw [h1L, add_zero]
    have hoff2 : countLeaves (pre ++ [1] ++ L₁) (pre ++ [1] ++ L₁).length =
        countLeaves pre pre.length + φ.toGraph.card := by
      rw [List.length_append, countLeaves, countNatPred_append_right _ (pre ++ [1]) L₁ le_rfl]
      change countLeaves (pre ++ [1]) (pre ++ [1]).length + countLeaves L₁ L₁.length = _
      rw [hoff1, countLeaves_mll]
    have h1 := ih₁ (pre ++ [1]) (L₂ ++ suf); rw [← hL1, hoff1] at h1
    have h2 := ih₂ (pre ++ [1] ++ L₁) suf; rw [← hL2, hoff2] at h2
    have htensLbl : ∀ i : Fin (φ.toGraph.card + ψ.toGraph.card),
        (tensGraph φ.toGraph ψ.toGraph).label i =
          match finSumFinEquiv.symm i with
          | .inl x => φ.toGraph.label x
          | .inr y => ψ.toGraph.label y := by
      intro i
      have := (SimpleGraph.FinVertexLabeledGraph.tensIso φ.toGraph ψ.toGraph).map_label i
      rw [SimpleGraph.FinVertexLabeledGraph.tensIso_apply] at this
      change (SimpleGraph.FinVertexLabeledGraph.tens φ.toGraph ψ.toGraph).toLabeledGraph.label i = _
      rw [← this, SimpleGraph.LabeledGraph.tens_label]
      cases finSumFinEquiv.symm i <;> rfl
    have htensAdj : ∀ u v : Fin (φ.toGraph.card + ψ.toGraph.card),
        (tensGraph φ.toGraph ψ.toGraph).graph.Adj u v ↔
          match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
          | .inl x, .inl y => φ.toGraph.graph.Adj x y
          | .inr x, .inr y => ψ.toGraph.graph.Adj x y
          | _, _ => True := by
      intro u v
      have := (SimpleGraph.FinVertexLabeledGraph.tensIso φ.toGraph
        ψ.toGraph).toSimpleGraphIso.map_adj_iff (v := u) (w := v)
      rw [SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
        SimpleGraph.FinVertexLabeledGraph.tensIso_apply] at this
      rw [← this, SimpleGraph.LabeledGraph.tens_graph, SimpleGraph.join_adj]
      cases finSumFinEquiv.symm u <;> cases finSumFinEquiv.symm v <;> simp
    have hLget1 : L.getD pre.length 0 = 1 := by
      rw [List.getD_eq_getElem (hn := by simp [L])]; simp [L]
    have hcross : ∀ (x : Fin φ.toGraph.card) (y : Fin ψ.toGraph.card),
        polishAdjB L (countLeaves pre pre.length + x.1)
          (countLeaves pre pre.length + (φ.toGraph.card + y.1)) = true := by
      intro x y
      obtain ⟨hx1, hx2, _⟩ := h1.1 x; obtain ⟨hy1, hy2, _⟩ := h2.1 y
      simp only [List.length_append, List.length_singleton, add_assoc] at hx1 hx2 hy1 hy2
      have hle_uv : countLeaves pre pre.length + x.1 ≤
          countLeaves pre pre.length + (φ.toGraph.card + y.1) := by omega
      simp only [polishAdjB, hle_uv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      refine ⟨by omega, pre.length, by omega, ⟨hLget1, ?_⟩, fun p' hp' ↦ ?_⟩
      · exact (inSubtreeB_of_subformula pre suf (.tens φ ψ)
          (leafPosOf L (countLeaves pre pre.length + (φ.toGraph.card + y.1)))
          (by simp only [mllFormulaToNatList, ← hL1_eq, ← hL2_eq, List.length_append,
                List.length_cons]
              omega)).mpr
          ⟨by omega, by
            simp only [mllFormulaToNatList, ← hL1_eq, ← hL2_eq, List.length_cons,
              List.length_append]
            omega⟩
      · by_cases hgt : pre.length < p'
        · right
          have hf := inSubtreeB_false_of_inside_left (pre ++ [1]) (L₂ ++ suf) φ
            (p := p') (q := leafPosOf L (countLeaves pre pre.length + (φ.toGraph.card + y.1)))
            (by simp; omega)
            (by simp only [List.length_append, List.length_singleton, ← hL1_eq]; omega)
            (by simp only [List.length_append, List.length_singleton, ← hL1_eq]; omega)
            (by simp only [← hL1_eq, List.length_append, List.length_singleton]; omega)
          rw [← hL1_eq, ← hL1] at hf; exact hf
        · exact Or.inl (Nat.le_of_not_lt hgt)
    refine ⟨fun i ↦ ?_, fun u v ↦ ?_⟩
    · let i' : Fin (φ.toGraph.card + ψ.toGraph.card) := i
      change pre.length ≤ leafPosOf L (countLeaves pre pre.length + i'.1) ∧
        leafPosOf L (countLeaves pre pre.length + i'.1) <
          pre.length + (mllFormulaToNatList (.tens φ ψ)).length ∧
        L.getD (leafPosOf L (countLeaves pre pre.length + i'.1)) 0 =
          atomToNat ((tensGraph φ.toGraph ψ.toGraph).label i') + 2
      rw [htensLbl i']
      cases hi : finSumFinEquiv.symm i' with
      | inl x =>
        have hval : i'.1 = x.1 := by
          have := (Equiv.symm_apply_eq finSumFinEquiv).mp hi; rw [this]; simp
        obtain ⟨ha, hb, hc⟩ := h1.1 x
        simp only [List.length_append, List.length_singleton] at ha hb
        rw [hval]
        exact ⟨by omega,
          by simp only [mllFormulaToNatList, ← hL1_eq, ← hL2_eq, List.length_cons,
               List.length_append]; omega,
          hc⟩
      | inr y =>
        have hval : i'.1 = φ.toGraph.card + y.1 := by
          have := (Equiv.symm_apply_eq finSumFinEquiv).mp hi; rw [this]; simp
        obtain ⟨ha, hb, hc⟩ := h2.1 y
        simp only [List.length_append, List.length_singleton] at ha hb
        rw [hval, ← add_assoc]
        exact ⟨by omega,
          by simp only [mllFormulaToNatList, ← hL1_eq, ← hL2_eq, List.length_cons,
               List.length_append]; omega,
          hc⟩
    · let u' : Fin (φ.toGraph.card + ψ.toGraph.card) := u
      let v' : Fin (φ.toGraph.card + ψ.toGraph.card) := v
      change (tensGraph φ.toGraph ψ.toGraph).graph.Adj u' v' ↔
        polishAdjB L (countLeaves pre pre.length + u'.1) (countLeaves pre pre.length + v'.1) = true
      rw [htensAdj u' v']
      cases hu : finSumFinEquiv.symm u' with
      | inl x =>
        have hxu : u'.1 = x.1 := by
          have := (Equiv.symm_apply_eq finSumFinEquiv).mp hu; rw [this]; simp
        cases hv : finSumFinEquiv.symm v' with
        | inl y =>
          have hyv : v'.1 = y.1 := by
            have := (Equiv.symm_apply_eq finSumFinEquiv).mp hv; rw [this]; simp
          rw [hxu, hyv]; exact h1.2 x y
        | inr y =>
          have hyv : v'.1 = φ.toGraph.card + y.1 := by
            have := (Equiv.symm_apply_eq finSumFinEquiv).mp hv; rw [this]; simp
          rw [hxu, hyv, hcross x y]; simp
      | inr x =>
        have hxu : u'.1 = φ.toGraph.card + x.1 := by
          have := (Equiv.symm_apply_eq finSumFinEquiv).mp hu; rw [this]; simp
        cases hv : finSumFinEquiv.symm v' with
        | inl y =>
          have hyv : v'.1 = y.1 := by
            have := (Equiv.symm_apply_eq finSumFinEquiv).mp hv; rw [this]; simp
          rw [hxu, hyv, polishAdjB_symm, hcross y x]; simp
        | inr y =>
          have hyv : v'.1 = φ.toGraph.card + y.1 := by
            have := (Equiv.symm_apply_eq finSumFinEquiv).mp hv; rw [this]; simp
          rw [hxu, hyv, ← add_assoc, ← add_assoc]; exact h2.2 x y

private lemma graphToNatList_mllToGraph_eq (φ : MLLFormula) :
    graphToNatList φ.toGraph = polishToGraphNatList (mllFormulaToNatList φ) := by
  set L := mllFormulaToNatList φ
  set n := φ.toGraph.card
  have hcnt : countLeaves L L.length = n := countLeaves_mll φ
  have hchar := mllToGraph_polish_char φ [] []
  simp only [List.nil_append, List.append_nil, countLeaves, countNatPred, List.range_zero,
    List.filter_nil, List.length_nil, zero_add] at hchar
  refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
  · simp only [graphToNatList_def, polishToGraphNatList, hcnt, List.length_cons,
      List.length_append, List.length_ofFn, List.length_map, List.length_range, n]
    omega
  · dsimp only [polishToGraphNatList] at h2 ⊢
    rw [List.getElem_map, List.getElem_range]
    simp only [polishGraphElem, hcnt]
    by_cases h0 : idx = 0
    · subst h0; simp [graphToNatList_def, n]
    · by_cases hle : idx ≤ n
      · simp only [h0, ↓reduceIte, hle]
        have hidx1 : idx - 1 < n := by omega
        have hgl : (graphToNatList φ.toGraph)[idx] =
            atomToNat (φ.toGraph.label ⟨idx - 1, hidx1⟩) := by
          simp only [graphToNatList_def, List.cons_append]
          obtain ⟨k, rfl⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
          rw [List.getElem_cons_succ, List.getElem_append_left (by simp; omega)]
          simp
        rw [hgl, (hchar.1 ⟨idx - 1, hidx1⟩).2.2]
        omega
      · simp only [h0, ↓reduceIte, hle]
        have hlen1 : (graphToNatList φ.toGraph).length = 1 + n + n * n := by
          simp only [graphToNatList_def, List.length_cons, List.length_append, List.length_ofFn, n]
          omega
        have hp : idx - (1 + n) < n * n := by omega
        have hgl : (graphToNatList φ.toGraph)[idx] =
            (let _ := Classical.decRel φ.toGraph.graph.Adj
             if φ.toGraph.graph.Adj
                 ⟨(idx - (1 + n)) / n, Nat.div_lt_of_lt_mul hp⟩
                 ⟨(idx - (1 + n)) % n,
                   Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp))⟩
             then 1 else 0) := by
          simp only [graphToNatList_def, List.cons_append]
          obtain ⟨k, rfl⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
          rw [List.getElem_cons_succ, List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn]
          congr 1
          exact propext (iff_of_eq (by
            congr 1 <;> apply Fin.ext <;> dsimp [n] <;> congr 1 <;> omega))
        rw [hgl]
        have hadj := hchar.2
          ⟨(idx - (1 + n)) / n, Nat.div_lt_of_lt_mul hp⟩
          ⟨(idx - (1 + n)) % n,
            Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp))⟩
        classical
        by_cases hA : φ.toGraph.graph.Adj
            ⟨(idx - (1 + n)) / n, Nat.div_lt_of_lt_mul hp⟩
            ⟨(idx - (1 + n)) % n,
              Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp))⟩
        · have hpb : polishAdjB L ((idx - (1 + n)) / n) ((idx - (1 + n)) % n) = true :=
            hadj.mp hA
          simp [hA, hpb]
        · have hf : polishAdjB L ((idx - (1 + n)) / n) ((idx - (1 + n)) % n) = false := by
            cases hb : polishAdjB L ((idx - (1 + n)) / n) ((idx - (1 + n)) % n)
            · rfl
            · exact absurd (hadj.mpr hb) hA
          simp [hA, hf]

/-! ### 3. Polynomial-Time Computability of `MLLFormula.toGraph` -/

private lemma computableInPolyTime_countNatPred (P : ℕ → Bool)
    (hP : ComputableInPolyTime encodeBinaryNat encodeBool P) :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p : List ℕ × ℕ ↦ countNatPred P p.1 p.2) := by
  have hpred : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit) encodeBool
      (fun q : (List ℕ × ℕ) × ℕ ↦ P (q.1.1.getD q.2 0)) :=
    (((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).prodMk
      (computableInPolyTime_snd _ _)).comp (computableInPolyTime_getD_binaryNatList.comp hP)
  exact (computableInPolyTime_snd encodeBinaryNatList unaryUnit).count_lt hpred

private lemma computableInPolyTime_countLeaves :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p : List ℕ × ℕ ↦ countLeaves p.1 p.2) :=
  computableInPolyTime_countNatPred (fun x ↦ decide (2 ≤ x))
    (((computableInPolyTime_const encodeBinaryNat encodeBinaryNat 2).prodMk
      (computableInPolyTime_id encodeBinaryNat)).comp computableInPolyTime_le_binary)

private lemma computableInPolyTime_countOps :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p : List ℕ × ℕ ↦ countOps p.1 p.2) :=
  computableInPolyTime_countNatPred (fun x ↦ decide (x < 2))
    (((computableInPolyTime_id encodeBinaryNat).prodMk
      (computableInPolyTime_const encodeBinaryNat encodeBinaryNat 2)).comp
      computableInPolyTime_lt_binary)

private lemma computableInPolyTime_inSubtreeB :
    ComputableInPolyTime
      (encodeProdList encodeBinaryNatList (encodeProdList unaryUnit unaryUnit)) encodeBool
      (fun x : List ℕ × (ℕ × ℕ) ↦ inSubtreeB x.1 x.2.1 x.2.2) := by
  let eX := encodeProdList encodeBinaryNatList (encodeProdList unaryUnit unaryUnit)
  have hL : ComputableInPolyTime eX encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hp : ComputableInPolyTime eX unaryUnit (fun x ↦ x.2.1) :=
    (computableInPolyTime_snd _ _).comp (computableInPolyTime_fst _ _)
  have hq : ComputableInPolyTime eX unaryUnit (fun x ↦ x.2.2) :=
    (computableInPolyTime_snd _ _).comp (computableInPolyTime_snd _ _)
  have hle_pq : ComputableInPolyTime eX encodeBool (fun x ↦ decide (x.2.1 ≤ x.2.2)) :=
    (hp.prodMk hq).comp computableInPolyTime_le_unary
  have hbd : ComputableInPolyTime eX unaryUnit (fun x ↦ x.2.2 + 1) :=
    hq.comp computableInPolyTime_succ_unary
  let eXR := encodeProdList eX unaryUnit
  have hL' : ComputableInPolyTime eXR encodeBinaryNatList (fun y ↦ y.1.1) :=
    (computableInPolyTime_fst _ _).comp hL
  have hp' : ComputableInPolyTime eXR unaryUnit (fun y ↦ y.1.2.1) :=
    (computableInPolyTime_fst _ _).comp hp
  have hr' : ComputableInPolyTime eXR unaryUnit (fun y ↦ y.2) := computableInPolyTime_snd _ _
  have hnotlt : ComputableInPolyTime eXR encodeBool (fun y ↦ !(decide (y.1.2.1 < y.2))) :=
    ((hp'.prodMk hr').comp computableInPolyTime_lt_unary).not
  have hLr : ComputableInPolyTime eXR unaryUnit (fun y ↦ countLeaves y.1.1 y.2) :=
    (hL'.prodMk hr').comp computableInPolyTime_countLeaves
  have hLp : ComputableInPolyTime eXR unaryUnit (fun y ↦ countLeaves y.1.1 y.1.2.1) :=
    (hL'.prodMk hp').comp computableInPolyTime_countLeaves
  have hOr : ComputableInPolyTime eXR unaryUnit (fun y ↦ countOps y.1.1 y.2) :=
    (hL'.prodMk hr').comp computableInPolyTime_countOps
  have hOp : ComputableInPolyTime eXR unaryUnit (fun y ↦ countOps y.1.1 y.1.2.1) :=
    (hL'.prodMk hp').comp computableInPolyTime_countOps
  have hcmp : ComputableInPolyTime eXR encodeBool
      (fun y ↦ decide (countLeaves y.1.1 y.2 - countLeaves y.1.1 y.1.2.1 ≤
        countOps y.1.1 y.2 - countOps y.1.1 y.1.2.1)) :=
    (((hLr.prodMk hLp).comp computableInPolyTime_sub_unary).prodMk
      ((hOr.prodMk hOp).comp computableInPolyTime_sub_unary)).comp computableInPolyTime_le_unary
  exact hle_pq.and (hbd.forall_lt (hnotlt.or hcmp))

private lemma computableInPolyTime_leafPosOf :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p : List ℕ × ℕ ↦ leafPosOf p.1 p.2) := by
  let eP := encodeProdList encodeBinaryNatList unaryUnit
  have hbd : ComputableInPolyTime eP unaryUnit (fun p ↦ p.1.length) :=
    (computableInPolyTime_fst _ _).comp computableInPolyTime_length_binaryNatList
  let ePJ := encodeProdList eP unaryUnit
  have hL : ComputableInPolyTime ePJ encodeBinaryNatList (fun y ↦ y.1.1) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
  have hi : ComputableInPolyTime ePJ unaryUnit (fun y ↦ y.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hj1 : ComputableInPolyTime ePJ unaryUnit (fun y ↦ y.2 + 1) :=
    (computableInPolyTime_snd _ _).comp computableInPolyTime_succ_unary
  have hpred : ComputableInPolyTime ePJ encodeBool
      (fun y ↦ decide (countLeaves y.1.1 (y.2 + 1) ≤ y.1.2)) :=
    (((hL.prodMk hj1).comp computableInPolyTime_countLeaves).prodMk hi).comp
      computableInPolyTime_le_unary
  exact hbd.count_lt hpred

private lemma computableInPolyTime_polishAdjB :
    ComputableInPolyTime
      (encodeProdList encodeBinaryNatList (encodeProdList unaryUnit unaryUnit)) encodeBool
      (fun x : List ℕ × (ℕ × ℕ) ↦ polishAdjB x.1 x.2.1 x.2.2) := by
  let eX := encodeProdList encodeBinaryNatList (encodeProdList unaryUnit unaryUnit)
  have hL : ComputableInPolyTime eX encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hu : ComputableInPolyTime eX unaryUnit (fun x ↦ x.2.1) :=
    (computableInPolyTime_snd _ _).comp (computableInPolyTime_fst _ _)
  have hv : ComputableInPolyTime eX unaryUnit (fun x ↦ x.2.2) :=
    (computableInPolyTime_snd _ _).comp (computableInPolyTime_snd _ _)
  have hle : ComputableInPolyTime eX encodeBool (fun x ↦ decide (x.2.1 ≤ x.2.2)) :=
    (hu.prodMk hv).comp computableInPolyTime_le_unary
  have hne : ComputableInPolyTime eX encodeBool (fun x ↦ decide (x.2.1 ≠ x.2.2)) :=
    ((hu.prodMk hv).comp computableInPolyTime_eq_unary).not.of_eq fun x ↦ by simp
  have ha : ComputableInPolyTime eX unaryUnit (fun x ↦ if x.2.1 ≤ x.2.2 then x.2.1 else x.2.2) :=
    (hle.ite hu hv).of_eq fun x ↦ by simp
  have hb : ComputableInPolyTime eX unaryUnit (fun x ↦ if x.2.1 ≤ x.2.2 then x.2.2 else x.2.1) :=
    (hle.ite hv hu).of_eq fun x ↦ by simp
  have hpa : ComputableInPolyTime eX unaryUnit
      (fun x ↦ leafPosOf x.1 (if x.2.1 ≤ x.2.2 then x.2.1 else x.2.2)) :=
    (hL.prodMk ha).comp computableInPolyTime_leafPosOf
  have hpb : ComputableInPolyTime eX unaryUnit
      (fun x ↦ leafPosOf x.1 (if x.2.1 ≤ x.2.2 then x.2.2 else x.2.1)) :=
    (hL.prodMk hb).comp computableInPolyTime_leafPosOf
  let eXP := encodeProdList eX unaryUnit
  have hL1 : ComputableInPolyTime eXP encodeBinaryNatList (fun y ↦ y.1.1) :=
    (computableInPolyTime_fst _ _).comp hL
  have hpa1 : ComputableInPolyTime eXP unaryUnit
      (fun y ↦ leafPosOf y.1.1 (if y.1.2.1 ≤ y.1.2.2 then y.1.2.1 else y.1.2.2)) :=
    (computableInPolyTime_fst _ _).comp hpa
  have hpb1 : ComputableInPolyTime eXP unaryUnit
      (fun y ↦ leafPosOf y.1.1 (if y.1.2.1 ≤ y.1.2.2 then y.1.2.2 else y.1.2.1)) :=
    (computableInPolyTime_fst _ _).comp hpb
  have hp1 : ComputableInPolyTime eXP unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have his1 : ComputableInPolyTime eXP encodeBool (fun y ↦ decide (y.1.1.getD y.2 0 = 1)) :=
    (((hL1.prodMk hp1).comp computableInPolyTime_getD_binaryNatList).prodMk
      (computableInPolyTime_const eXP encodeBinaryNat 1)).comp computableInPolyTime_eq_binary
  have hsub1 : ComputableInPolyTime eXP encodeBool
      (fun y ↦ inSubtreeB y.1.1 y.2
        (leafPosOf y.1.1 (if y.1.2.1 ≤ y.1.2.2 then y.1.2.2 else y.1.2.1))) :=
    (hL1.prodMk (hp1.prodMk hpb1)).comp computableInPolyTime_inSubtreeB
  let eXPP := encodeProdList eXP unaryUnit
  have hL2 : ComputableInPolyTime eXPP encodeBinaryNatList (fun z ↦ z.1.1.1) :=
    (computableInPolyTime_fst _ _).comp hL1
  have hpb2 : ComputableInPolyTime eXPP unaryUnit
      (fun z ↦ leafPosOf z.1.1.1 (if z.1.1.2.1 ≤ z.1.1.2.2 then z.1.1.2.2 else z.1.1.2.1)) :=
    (computableInPolyTime_fst _ _).comp hpb1
  have hp2 : ComputableInPolyTime eXPP unaryUnit (fun z ↦ z.1.2) :=
    (computableInPolyTime_fst _ _).comp hp1
  have hp'2 : ComputableInPolyTime eXPP unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hinner : ComputableInPolyTime eXPP encodeBool
      (fun z ↦ !(decide (z.1.2 < z.2)) ||
        !(inSubtreeB z.1.1.1 z.2
          (leafPosOf z.1.1.1 (if z.1.1.2.1 ≤ z.1.1.2.2 then z.1.1.2.2 else z.1.1.2.1)))) :=
    (((hp2.prodMk hp'2).comp computableInPolyTime_lt_unary).not).or
      (((hL2.prodMk (hp'2.prodMk hpb2)).comp computableInPolyTime_inSubtreeB).not)
  have hmax : ComputableInPolyTime eXP encodeBool
      (fun y ↦ (List.range (leafPosOf y.1.1
          (if y.1.2.1 ≤ y.1.2.2 then y.1.2.1 else y.1.2.2))).all
        fun p' ↦ !(decide (y.2 < p')) ||
          !(inSubtreeB y.1.1 p'
            (leafPosOf y.1.1 (if y.1.2.1 ≤ y.1.2.2 then y.1.2.2 else y.1.2.1)))) :=
    hpa1.forall_lt hinner
  exact hne.and (hpa.exists_lt ((his1.and hsub1).and hmax))

private lemma computableInPolyTime_polishGraphElem :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun p : List ℕ × ℕ ↦ polishGraphElem p.1 p.2) := by
  let eP := encodeProdList encodeBinaryNatList unaryUnit
  have hL : ComputableInPolyTime eP encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hidx : ComputableInPolyTime eP unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hn : ComputableInPolyTime eP unaryUnit (fun p ↦ countLeaves p.1 p.1.length) :=
    (hL.prodMk (hL.comp computableInPolyTime_length_binaryNatList)).comp
      computableInPolyTime_countLeaves
  have hc0 : ComputableInPolyTime eP encodeBool (fun p ↦ decide (p.2 = 0)) :=
    (hidx.prodMk (computableInPolyTime_const eP unaryUnit 0)).comp computableInPolyTime_eq_unary
  have hcle : ComputableInPolyTime eP encodeBool
      (fun p ↦ decide (p.2 ≤ countLeaves p.1 p.1.length)) :=
    (hidx.prodMk hn).comp computableInPolyTime_le_unary
  have hnBin : ComputableInPolyTime eP encodeBinaryNat (fun p ↦ countLeaves p.1 p.1.length) :=
    hn.comp computableInPolyTime_unaryUnit_to_binaryNat
  have hidxSub1 : ComputableInPolyTime eP unaryUnit (fun p ↦ p.2 - 1) :=
    (hidx.prodMk (computableInPolyTime_const eP unaryUnit 1)).comp computableInPolyTime_sub_unary
  have hlbl : ComputableInPolyTime eP encodeBinaryNat
      (fun p ↦ p.1.getD (leafPosOf p.1 (p.2 - 1)) 0 - 2) :=
    (((hL.prodMk ((hL.prodMk hidxSub1).comp computableInPolyTime_leafPosOf)).comp
      computableInPolyTime_getD_binaryNatList).prodMk
      (computableInPolyTime_const eP encodeBinaryNat 2)).comp computableInPolyTime_sub_binary
  have h1n : ComputableInPolyTime eP unaryUnit (fun p ↦ 1 + countLeaves p.1 p.1.length) :=
    ((computableInPolyTime_const eP unaryUnit 1).prodMk hn).comp computableInPolyTime_add_unary
  have hp : ComputableInPolyTime eP unaryUnit (fun p ↦ p.2 - (1 + countLeaves p.1 p.1.length)) :=
    (hidx.prodMk h1n).comp computableInPolyTime_sub_unary
  have hu : ComputableInPolyTime eP unaryUnit
      (fun p ↦ (p.2 - (1 + countLeaves p.1 p.1.length)) / countLeaves p.1 p.1.length) :=
    (hp.prodMk hn).comp computableInPolyTime_div_unary
  have hv : ComputableInPolyTime eP unaryUnit
      (fun p ↦ (p.2 - (1 + countLeaves p.1 p.1.length)) % countLeaves p.1 p.1.length) :=
    (hp.prodMk hn).comp computableInPolyTime_mod_unary
  have hadjB : ComputableInPolyTime eP encodeBool
      (fun p ↦ polishAdjB p.1
        ((p.2 - (1 + countLeaves p.1 p.1.length)) / countLeaves p.1 p.1.length)
        ((p.2 - (1 + countLeaves p.1 p.1.length)) % countLeaves p.1 p.1.length)) :=
    (hL.prodMk (hu.prodMk hv)).comp computableInPolyTime_polishAdjB
  have hadjN : ComputableInPolyTime eP encodeBinaryNat
      (fun p ↦ if polishAdjB p.1
          ((p.2 - (1 + countLeaves p.1 p.1.length)) / countLeaves p.1 p.1.length)
          ((p.2 - (1 + countLeaves p.1 p.1.length)) % countLeaves p.1 p.1.length)
        then 1 else 0) :=
    hadjB.ite (computableInPolyTime_const eP encodeBinaryNat 1)
      (computableInPolyTime_const eP encodeBinaryNat 0)
  exact (hc0.ite hnBin (hcle.ite hlbl hadjN)).of_eq fun p ↦ by
    simp [polishGraphElem]

private lemma computableInPolyTime_polishToGraphNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList polishToGraphNatList := by
  have hn : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun L ↦ countLeaves L L.length) :=
    ((computableInPolyTime_id encodeBinaryNatList).prodMk
      computableInPolyTime_length_binaryNatList).comp computableInPolyTime_countLeaves
  have h1n : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun L ↦ 1 + countLeaves L L.length) :=
    ((computableInPolyTime_const encodeBinaryNatList unaryUnit 1).prodMk hn).comp
      computableInPolyTime_add_unary
  have hnn : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun L ↦ countLeaves L L.length * countLeaves L L.length) :=
    (hn.prodMk hn).comp computableInPolyTime_mul_unary
  have hbd : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun L ↦ 1 + countLeaves L L.length + countLeaves L L.length * countLeaves L L.length) :=
    (h1n.prodMk hnn).comp computableInPolyTime_add_unary
  exact (hbd.build_binaryNatList computableInPolyTime_polishGraphElem).of_eq fun L ↦ rfl

/-- The cograph translation `MLLFormula.toGraph : MLLFormula → Graph` is computable in polynomial
time under the canonical binary encodings `encodeMLLFormula` and `encodeGraph`. -/
public theorem computableInPolyTime_mllToGraph :
    Computability.ComputableInPolyTime encodeMLLFormula encodeGraph MLLFormula.toGraph := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_polishToGraphNatList with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with
        outputsFun := fun φ ↦ by
          simpa [encodeMLLFormula_def, encodeGraph_def, graphToNatList_mllToGraph_eq] using
            M.outputsFun (mllFormulaToNatList φ) }⟩

end

end Papers.arxiv_2012_01102
