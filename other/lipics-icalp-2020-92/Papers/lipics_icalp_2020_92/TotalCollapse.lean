module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Thomas
   Watson, "Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity",
   lipics-icalp-2020-92, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.92. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_92.Inclusions
import CslibFrontier.Computability.Communication.Announce
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Tactic.Linarith

/-!
# Total Function Collapse (Theorem 2)

Formalizes Section 4 and Theorem 2 of `lipics-icalp-2020-92`: for total two-party Boolean
functions and every constant `q : ℕ`,

* `P_‖^{NP[q]cc} = NP(q+1)^cc ∩ coNP(q+1)^cc`
* `P_‖^{RP[q]cc} = RP(q+1)^cc ∩ coRP(q+1)^cc`

The proof uses an Aho–Ullman–Yannakakis-style deterministic halving protocol to separate the
disjoint top-level monochromatic rectangle covers of the `C(q+1)` and `coC(q+1)` protocols
(converting the top-level `RP^cc` protocols to `NP^cc` covers with `+ O(log n)` overhead in the
randomized case via `exists_npCc_cover_of_rpCc`), then drops the top level at each leaf using
`Δ_{q+1}(z_1, ..., z_q, 0) = Δ_q(z_1, ..., z_q)`.
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Finset

/-! ### Deterministic halving separator for disjoint rectangle lists -/

/-- Given two finite lists `U, V` of combinatorial rectangles that are pairwise disjoint, there is
a deterministic protocol of depth at most `2 · NPcc.cost U · NPcc.cost V` outputting `true` on
`⋃ U` and `false` on `⋃ V`. -/
theorem exists_disjoint_cover_separator {X Y : Type*} (U V : NPcc X Y)
    (hdisj : ∀ u ∈ U, ∀ v ∈ V, ∀ x y, ¬(x ∈ u.1 ∧ y ∈ u.2 ∧ x ∈ v.1 ∧ y ∈ v.2)) :
    ∃ p : Protocol X Y Bool,
      p.depth ≤ 2 * NPcc.cost U * NPcc.cost V ∧
      (∀ x y, NPcc.Accepts U x y → p.run x y = true) ∧
      (∀ x y, NPcc.Accepts V x y → p.run x y = false) := by
  classical
  let rowMeets (S : Finset (Fin V.length)) (i : Fin U.length) : Finset (Fin V.length) :=
    S.filter fun j => ((U[i]).1 ∩ (V[j]).1).Nonempty
  let colMeets (S : Finset (Fin V.length)) (i : Fin U.length) : Finset (Fin V.length) :=
    S.filter fun j => ((U[i]).2 ∩ (V[j]).2).Nonempty
  have hsum_le : ∀ (S : Finset (Fin V.length)) (i : Fin U.length),
      #(rowMeets S i) + #(colMeets S i) ≤ #S := by
    intro S i
    have hinter : rowMeets S i ∩ colMeets S i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjr, hjc⟩ := Finset.mem_inter.mp hj
      obtain ⟨x, hxu, hxv⟩ := (Finset.mem_filter.mp hjr).2
      obtain ⟨y, hyu, hyv⟩ := (Finset.mem_filter.mp hjc).2
      exact hdisj (U[i]) (List.getElem_mem _) (V[j]) (List.getElem_mem _) x y ⟨hxu, hyu, hxv, hyv⟩
    have hunion : rowMeets S i ∪ colMeets S i ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_union_add_card_inter (rowMeets S i) (colMeets S i)
    rw [hinter, Finset.card_empty, add_zero] at hcard
    exact hcard ▸ Finset.card_le_card hunion
  have hrec : ∀ (r : ℕ) (S : Finset (Fin V.length)),
      ∃ p : Protocol X Y Bool,
        p.depth ≤ r * (2 * NPcc.cost U) ∧
        (#S < 2 ^ r →
          (∀ x y, NPcc.Accepts U x y → p.run x y = true) ∧
          (∀ x y, (∃ j ∈ S, x ∈ (V[j]).1 ∧ y ∈ (V[j]).2) → p.run x y = false)) := by
    intro r
    induction r with
    | zero =>
      intro S
      refine ⟨.output true, by simp, fun hS => ⟨fun _ _ _ => rfl, fun x y ⟨j, hj, _⟩ => ?_⟩⟩
      have hpos : 0 < #S := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    | succ r ih =>
      intro S
      choose! next hnext_depth hnext_spec using ih
      let goodA (x : X) (i : Fin U.length) : Prop :=
        x ∈ (U[i]).1 ∧ 2 * #(rowMeets S i) ≤ #S
      let goodB (y : Y) (i : Fin U.length) : Prop :=
        y ∈ (U[i]).2 ∧ 2 * #(colMeets S i) ≤ #S
      let choiceA (x : X) : Option (Fin U.length) :=
        if h : ∃ i, goodA x i then some h.choose else none
      let choiceB (y : Y) : Option (Fin U.length) :=
        if h : ∃ i, goodB y i then some h.choose else none
      have hcard : Fintype.card (Option (Fin U.length)) = U.length + 1 := by simp
      obtain ⟨qa, hqa_depth, hqa_run⟩ := Protocol.exists_run_eq_left (Y := Y) choiceA
      obtain ⟨qb, hqb_depth, hqb_run⟩ := Protocol.exists_run_eq_right (X := X) choiceB
      rw [hcard] at hqa_depth hqb_depth
      let afterB : Option (Fin U.length) → Protocol X Y Bool
        | some i => next (colMeets S i)
        | none => .output false
      let afterA : Option (Fin U.length) → Protocol X Y Bool
        | some i => next (rowMeets S i)
        | none => qb.bind afterB
      refine ⟨qa.bind afterA, ?_, fun hS => ⟨?_, ?_⟩⟩
      · set c := NPcc.cost U
        have hc_eq : c = Nat.clog 2 (U.length + 1) := rfl
        have hB : ∀ o, (afterB o).depth ≤ r * (2 * c) := by
          rintro (_ | i)
          · simp [afterB]
          · exact hnext_depth _
        have hA : ∀ o, (afterA o).depth ≤ c + r * (2 * c) := by
          rintro (_ | i)
          · exact (Protocol.depth_bind_le hB).trans (by change qb.depth + _ ≤ _; omega)
          · exact (hnext_depth _).trans (by omega)
        have hmul : (r + 1) * (2 * c) = r * (2 * c) + 2 * c := by ring
        refine (Protocol.depth_bind_le hA).trans ?_
        change qa.depth + (c + r * (2 * c)) ≤ _
        omega
      · intro x y ⟨u, huU, hxu, hyu⟩
        obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem huU
        let i_star : Fin U.length := ⟨i₀, hi₀⟩
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
        rw [Protocol.run_bind, hqa_run]
        by_cases hA : ∃ i, goodA x i
        · have hi := hA.choose_spec
          simp only [choiceA, dite_eq_left hA, afterA]
          exact (hnext_spec (rowMeets S hA.choose) (by omega)).1 x y ⟨U[i₀], huU, hxu, hyu⟩
        · by_cases hB : ∃ i, goodB y i
          · have hi := hB.choose_spec
            simp only [choiceA, dite_eq_right hA, afterA, Protocol.run_bind, hqb_run, choiceB,
              dite_eq_left hB, afterB]
            exact (hnext_spec (colMeets S hB.choose) (by omega)).1 x y ⟨U[i₀], huU, hxu, hyu⟩
          · have hsum := hsum_le S i_star
            have hA' : ¬2 * #(rowMeets S i_star) ≤ #S := fun h => hA ⟨i_star, hxu, h⟩
            have hB' : ¬2 * #(colMeets S i_star) ≤ #S := fun h => hB ⟨i_star, hyu, h⟩
            omega
      · intro x y ⟨j, hjS, hxj, hyj⟩
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
        rw [Protocol.run_bind, hqa_run]
        by_cases hA : ∃ i, goodA x i
        · have hi := hA.choose_spec
          simp only [choiceA, dite_eq_left hA, afterA]
          refine (hnext_spec (rowMeets S hA.choose) (by omega)).2 x y ⟨j, ?_, hxj, hyj⟩
          exact Finset.mem_filter.mpr ⟨hjS, x, hi.1, hxj⟩
        · by_cases hB : ∃ i, goodB y i
          · have hi := hB.choose_spec
            simp only [choiceA, dite_eq_right hA, afterA, Protocol.run_bind, hqb_run, choiceB,
              dite_eq_left hB, afterB]
            refine (hnext_spec (colMeets S hB.choose) (by omega)).2 x y ⟨j, ?_, hxj, hyj⟩
            exact Finset.mem_filter.mpr ⟨hjS, y, hi.1, hyj⟩
          · simp [choiceA, dite_eq_right hA, afterA, Protocol.run_bind, hqb_run, choiceB,
              dite_eq_right hB, afterB]
  obtain ⟨p, hp_depth, hp_spec⟩ := hrec (NPcc.cost V) Finset.univ
  have huniv : #(Finset.univ : Finset (Fin V.length)) < 2 ^ NPcc.cost V := by
    simpa using Nat.lt_of_succ_le (NPcc.length_add_one_le_two_pow_cost V)
  obtain ⟨hU, hV⟩ := hp_spec huniv
  refine ⟨p, hp_depth.trans_eq (by ring), hU, fun x y ⟨v, hvV, hxv, hyv⟩ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvV
  exact hV x y ⟨⟨j, hj⟩, Finset.mem_univ _, hxv, hyv⟩

/-! ### Quantitative total-function collapse (NP and RP cases) -/

/-- Quantitative NP collapse for total functions:
`P_‖^{NP[q]cc}(F) ≤ 2 · k₁ · k₂ + k₁ + k₂` where `k₁ = NP(q+1)^cc(F)` and
`k₂ = coNP(q+1)^cc(F)`. -/
theorem pParNpCcComplexity_le_of_total (q : ℕ) {X Y : Type*} (F : X → Y → Bool) :
    pParNpCcComplexity q (ofTotalComm F) ≤
      2 * npqCcComplexity (q + 1) (ofTotalComm F) *
          npqCcComplexity (q + 1) (ofTotalComm fun x y => !F x y) +
        (npqCcComplexity (q + 1) (ofTotalComm F) +
          npqCcComplexity (q + 1) (ofTotalComm fun x y => !F x y)) := by
  by_cases h1 : npqCcComplexity (q + 1) (ofTotalComm F) = ⊤
  · rw [h1, top_add, add_top]; exact le_top
  by_cases h2 : npqCcComplexity (q + 1) (ofTotalComm fun x y => !F x y) = ⊤
  · rw [h2, add_top, add_top]; exact le_top
  obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp h1
  obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp h2
  obtain ⟨P₁, hP₁, hcost₁⟩ := npqCcComplexity_le_iff.mp hk₁.symm.le
  obtain ⟨P₂, hP₂, hcost₂⟩ := npqCcComplexity_le_iff.mp hk₂.symm.le
  set U := P₁ (Fin.last q)
  set V := P₂ (Fin.last q)
  have hdisj : ∀ u ∈ U, ∀ v ∈ V, ∀ x y, ¬(x ∈ u.1 ∧ y ∈ u.2 ∧ x ∈ v.1 ∧ y ∈ v.2) := by
    intro u hu v hv x y ⟨hxu, hyu, hxv, hyv⟩
    have hUtrue : NPcc.eval U x y = true := (NPcc.eval_eq_true_iff U x y).mpr ⟨u, hu, hxu, hyu⟩
    have hVtrue : NPcc.eval V x y = true := (NPcc.eval_eq_true_iff V x y).mpr ⟨v, hv, hxv, hyv⟩
    have hF1 : F x y = decide (Odd (q + 1)) := by
      have hev := hP₁ x y (F x y) rfl
      have hvec : (fun i : Fin (q + 1) => NPcc.eval (P₁ i) x y) =
          Fin.snoc (fun i : Fin q => NPcc.eval (P₁ i.castSucc) x y) true := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [U] using hUtrue
        · simp
      rw [NPqCc.eval_eq_delta, hvec, delta_snoc_true] at hev
      exact hev.symm
    have hF2 : (!F x y) = decide (Odd (q + 1)) := by
      have hev := hP₂ x y (!F x y) rfl
      have hvec : (fun i : Fin (q + 1) => NPcc.eval (P₂ i) x y) =
          Fin.snoc (fun i : Fin q => NPcc.eval (P₂ i.castSucc) x y) true := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [V] using hVtrue
        · simp
      rw [NPqCc.eval_eq_delta, hvec, delta_snoc_true] at hev
      exact hev.symm
    rw [hF1] at hF2
    cases h : decide (Odd (q + 1)) <;> simp [h] at hF2
  obtain ⟨p, hp_depth, hpU, hpV⟩ := exists_disjoint_cover_separator U V hdisj
  let leafT : PParNPccLeaf q X Y := ⟨fun v => !delta q v, Fin.init P₂⟩
  let leafF : PParNPccLeaf q X Y := ⟨delta q, Fin.init P₁⟩
  let Q : PParNPcc q X Y := p.map fun b => if b then leafT else leafF
  have hcomp : PParNPcc.Computes Q (ofTotalComm F) := by
    intro x y b hF
    have hb : b = F x y := (Option.some.inj hF).symm
    subst hb
    simp only [PParNPcc.eval_eq_run, Q, Protocol.run_map]
    cases hp : p.run x y
    · simp only [Bool.false_eq_true, ↓reduceIte, leafF]
      have hUfalse : NPcc.eval U x y = false := by
        rw [NPcc.eval_eq_false_iff]
        intro hacc
        exact Bool.false_ne_true.symm ((hpU x y hacc).symm.trans hp)
      have hev := hP₁ x y (F x y) rfl
      have hvec : (fun i : Fin (q + 1) => NPcc.eval (P₁ i) x y) =
          Fin.snoc (fun i : Fin q => NPcc.eval (Fin.init P₁ i) x y) false := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [U] using hUfalse
        · simp [Fin.init]
      rw [NPqCc.eval_eq_delta, hvec, delta_snoc_false] at hev
      exact hev
    · simp only [↓reduceIte, leafT]
      have hVfalse : NPcc.eval V x y = false := by
        rw [NPcc.eval_eq_false_iff]
        intro hacc
        exact Bool.false_ne_true ((hpV x y hacc).symm.trans hp)
      have hev := hP₂ x y (!F x y) rfl
      have hvec : (fun i : Fin (q + 1) => NPcc.eval (P₂ i) x y) =
          Fin.snoc (fun i : Fin q => NPcc.eval (Fin.init P₂ i) x y) false := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [V] using hVfalse
        · simp [Fin.init]
      rw [NPqCc.eval_eq_delta, hvec, delta_snoc_false] at hev
      simpa using congrArg (!·) hev
  refine (pParNpCcComplexity_le_of_computes hcomp).trans ?_
  have hU_le : NPcc.cost U ≤ k₁ :=
    (Finset.single_le_sum (f := fun i : Fin (q + 1) => NPcc.cost (P₁ i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last q))).trans hcost₁
  have hV_le : NPcc.cost V ≤ k₂ :=
    (Finset.single_le_sum (f := fun i : Fin (q + 1) => NPcc.cost (P₂ i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last q))).trans hcost₂
  have hinit₁ : NPqCc.cost (Fin.init P₁) ≤ k₁ := by
    have hsplit : NPqCc.cost P₁ = NPqCc.cost (Fin.init P₁) + NPcc.cost U := by
      simp [NPqCc.cost_eq_sum, Fin.sum_univ_castSucc, Fin.init, U]
    omega
  have hinit₂ : NPqCc.cost (Fin.init P₂) ≤ k₂ := by
    have hsplit : NPqCc.cost P₂ = NPqCc.cost (Fin.init P₂) + NPcc.cost V := by
      simp [NPqCc.cost_eq_sum, Fin.sum_univ_castSucc, Fin.init, V]
    omega
  have hQcost : PParNPcc.cost Q ≤ (2 * k₁ * k₂ + (k₁ + k₂) : ℕ) := by
    have hsup : (⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run Q x y).queries : ℕ∞)) ≤
        ((k₁ + k₂ : ℕ) : ℕ∞) := by
      refine iSup_le fun x => iSup_le fun y => ?_
      simp only [Q, Protocol.run_map]
      cases p.run x y <;> simp only [Bool.false_eq_true, ↓reduceIte, leafF, leafT]
      · exact_mod_cast hinit₁.trans (Nat.le_add_right k₁ k₂)
      · exact_mod_cast hinit₂.trans (Nat.le_add_left k₂ k₁)
    have hdep : (Q.depth : ℕ∞) ≤ ((2 * k₁ * k₂ : ℕ) : ℕ∞) := by
      simp only [Q, Protocol.depth_map]
      have hd : p.depth ≤ 2 * k₁ * k₂ :=
        hp_depth.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hU_le) hV_le)
      exact_mod_cast hd
    calc PParNPcc.cost Q
        ≤ ((2 * k₁ * k₂ : ℕ) : ℕ∞) + ((k₁ + k₂ : ℕ) : ℕ∞) := add_le_add hdep hsup
      _ = ((2 * k₁ * k₂ + (k₁ + k₂) : ℕ) : ℕ∞) := by push_cast; rfl
  rw [← hk₁, ← hk₂]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hQcost

/-- Quantitative RP collapse for total functions on finite domains:
`P_‖^{RP[q]cc}(F) ≤ 2 · (k₁ + L) · (k₂ + L) + k₁ + k₂` where
`L = ⌈log₂(⌈log₂(|X|·|Y| + 1)⌉ + 1)⌉`. -/
theorem pParRpCcComplexity_le_of_total (q : ℕ) {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → Bool) :
    let L := Nat.clog 2 (Nat.clog 2 (Fintype.card X * Fintype.card Y + 1) + 1)
    pParRpCcComplexity q (ofTotalComm F) ≤
      2 * (rpqCcComplexity (q + 1) (ofTotalComm F) + L) *
          (rpqCcComplexity (q + 1) (ofTotalComm fun x y => !F x y) + L) +
        (rpqCcComplexity (q + 1) (ofTotalComm F) +
          rpqCcComplexity (q + 1) (ofTotalComm fun x y => !F x y)) := by
  intro L
  by_cases h1 : rpqCcComplexity (q + 1) (ofTotalComm F) = ⊤
  · rw [h1, top_add, top_add, add_top]; exact le_top
  by_cases h2 : rpqCcComplexity (q + 1) (ofTotalComm fun x y => !F x y) = ⊤
  · rw [h2, top_add, add_top, add_top]; exact le_top
  obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp h1
  obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp h2
  obtain ⟨P₁, hP₁, hcost₁⟩ := rpqCcComplexity_le_iff.mp hk₁.symm.le
  obtain ⟨P₂, hP₂, hcost₂⟩ := rpqCcComplexity_le_iff.mp hk₂.symm.le
  classical
  set t := Nat.clog 2 (Fintype.card X * Fintype.card Y + 1)
  have hdepth₁ : PublicCoin.depth (P₁ (Fin.last q)) ≤ k₁ :=
    (Finset.single_le_sum (f := fun i : Fin (q + 1) => PublicCoin.depth (P₁ i))
      (fun _ _ => bot_le) (Finset.mem_univ (Fin.last q))).trans hcost₁
  have hdepth₂ : PublicCoin.depth (P₂ (Fin.last q)) ≤ k₂ :=
    (Finset.single_le_sum (f := fun i : Fin (q + 1) => PublicCoin.depth (P₂ i))
      (fun _ _ => bot_le) (Finset.mem_univ (Fin.last q))).trans hcost₂
  let S₁ : Finset (X × Y) :=
    Finset.univ.filter fun p => RPcc.ValidAt (P₁ (Fin.last q)) p.1 p.2 true
  let T₁ : Finset (X × Y) :=
    Finset.univ.filter fun p => RPcc.ValidAt (P₁ (Fin.last q)) p.1 p.2 false
  let S₂ : Finset (X × Y) :=
    Finset.univ.filter fun p => RPcc.ValidAt (P₂ (Fin.last q)) p.1 p.2 true
  let T₂ : Finset (X × Y) :=
    Finset.univ.filter fun p => RPcc.ValidAt (P₂ (Fin.last q)) p.1 p.2 false
  obtain ⟨U, hUS₁, hUT₁, hUlen⟩ := exists_npCc_cover_of_rpCc (k := k₁) hdepth₁ S₁ T₁
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => (Finset.mem_filter.mp hp).2)
  obtain ⟨V, hVS₂, hVT₂, hVlen⟩ := exists_npCc_cover_of_rpCc (k := k₂) hdepth₂ S₂ T₂
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => (Finset.mem_filter.mp hp).2)
  have hdisj : ∀ u ∈ U, ∀ v ∈ V, ∀ x y, ¬(x ∈ u.1 ∧ y ∈ u.2 ∧ x ∈ v.1 ∧ y ∈ v.2) := by
    intro u hu v hv x y ⟨hxu, hyu, hxv, hyv⟩
    obtain ⟨v₁, hv₁, hv₁F⟩ := hP₁ x y (F x y) rfl
    obtain ⟨v₂, hv₂, hv₂F⟩ := hP₂ x y (!F x y) rfl
    have h1true : v₁ (Fin.last q) = true := by
      cases h : v₁ (Fin.last q)
      · exact absurd ⟨u, hu, hxu, hyu⟩
          (hUT₁ (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hv₁ (Fin.last q)⟩))
      · rfl
    have h2true : v₂ (Fin.last q) = true := by
      cases h : v₂ (Fin.last q)
      · exact absurd ⟨v, hv, hxv, hyv⟩
          (hVT₂ (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hv₂ (Fin.last q)⟩))
      · rfl
    have hF1 : F x y = decide (Odd (q + 1)) := by
      have hsnoc : v₁ = Fin.snoc (Fin.init v₁) true := by
        rw [← h1true]; exact (Fin.snoc_init_self v₁).symm
      rw [hsnoc, delta_snoc_true] at hv₁F
      exact hv₁F.symm
    have hF2 : (!F x y) = decide (Odd (q + 1)) := by
      have hsnoc : v₂ = Fin.snoc (Fin.init v₂) true := by
        rw [← h2true]; exact (Fin.snoc_init_self v₂).symm
      rw [hsnoc, delta_snoc_true] at hv₂F
      exact hv₂F.symm
    rw [hF1] at hF2
    cases h : decide (Odd (q + 1)) <;> simp [h] at hF2
  obtain ⟨p, hp_depth, hpU, hpV⟩ := exists_disjoint_cover_separator U V hdisj
  let leafT : PParRPccLeaf q X Y := ⟨fun v => !delta q v, Fin.init P₂⟩
  let leafF : PParRPccLeaf q X Y := ⟨delta q, Fin.init P₁⟩
  let Q : PParRPcc q X Y := p.map fun b => if b then leafT else leafF
  have hcomp : PParRPcc.Computes Q (ofTotalComm F) := by
    intro x y b hF
    have hb : b = F x y := (Option.some.inj hF).symm
    subst hb
    simp only [Q, Protocol.run_map]
    cases hp : p.run x y
    · simp only [Bool.false_eq_true, ↓reduceIte, leafF]
      obtain ⟨v₁, hv₁, hv₁F⟩ := hP₁ x y (F x y) rfl
      have hlast : v₁ (Fin.last q) = false := by
        cases h : v₁ (Fin.last q)
        · rfl
        · have hacc := hUS₁ (x, y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hv₁ (Fin.last q)⟩)
          exact absurd ((hpU x y hacc).symm.trans hp) Bool.false_ne_true.symm
      have hsnoc : v₁ = Fin.snoc (Fin.init v₁) false := by
        rw [← hlast]; exact (Fin.snoc_init_self v₁).symm
      rw [hsnoc, delta_snoc_false] at hv₁F
      exact ⟨Fin.init v₁, fun i => hv₁ i.castSucc, hv₁F⟩
    · simp only [↓reduceIte, leafT]
      obtain ⟨v₂, hv₂, hv₂F⟩ := hP₂ x y (!F x y) rfl
      have hlast : v₂ (Fin.last q) = false := by
        cases h : v₂ (Fin.last q)
        · rfl
        · have hacc := hVS₂ (x, y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hv₂ (Fin.last q)⟩)
          exact absurd ((hpV x y hacc).symm.trans hp) Bool.false_ne_true
      have hsnoc : v₂ = Fin.snoc (Fin.init v₂) false := by
        rw [← hlast]; exact (Fin.snoc_init_self v₂).symm
      rw [hsnoc, delta_snoc_false] at hv₂F
      exact ⟨Fin.init v₂, fun i => hv₂ i.castSucc, by simpa using congrArg (!·) hv₂F⟩
  refine (pParRpCcComplexity_le_of_computes hcomp).trans ?_
  have hUcost : NPcc.cost U ≤ k₁ + L := by
    rw [NPcc.cost_le_iff]
    have hScard : S₁.card ≤ Fintype.card X * Fintype.card Y := by
      simpa [Fintype.card_prod] using Finset.card_le_univ S₁
    have ht_le : Nat.clog 2 (S₁.card + 1) ≤ t :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right hScard 1)
    have hpow : 1 ≤ 2 ^ k₁ := Nat.one_le_two_pow
    calc U.length + 1
        ≤ Nat.clog 2 (S₁.card + 1) * 2 ^ k₁ + 2 ^ k₁ := by omega
      _ = (Nat.clog 2 (S₁.card + 1) + 1) * 2 ^ k₁ := by ring
      _ ≤ (t + 1) * 2 ^ k₁ := Nat.mul_le_mul_right _ (Nat.add_le_add_right ht_le 1)
      _ ≤ 2 ^ L * 2 ^ k₁ := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) (t + 1))
      _ = 2 ^ (k₁ + L) := by rw [pow_add, mul_comm]
  have hVcost : NPcc.cost V ≤ k₂ + L := by
    rw [NPcc.cost_le_iff]
    have hScard : S₂.card ≤ Fintype.card X * Fintype.card Y := by
      simpa [Fintype.card_prod] using Finset.card_le_univ S₂
    have ht_le : Nat.clog 2 (S₂.card + 1) ≤ t :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right hScard 1)
    have hpow : 1 ≤ 2 ^ k₂ := Nat.one_le_two_pow
    calc V.length + 1
        ≤ Nat.clog 2 (S₂.card + 1) * 2 ^ k₂ + 2 ^ k₂ := by omega
      _ = (Nat.clog 2 (S₂.card + 1) + 1) * 2 ^ k₂ := by ring
      _ ≤ (t + 1) * 2 ^ k₂ := Nat.mul_le_mul_right _ (Nat.add_le_add_right ht_le 1)
      _ ≤ 2 ^ L * 2 ^ k₂ := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) (t + 1))
      _ = 2 ^ (k₂ + L) := by rw [pow_add, mul_comm]
  have hinit₁ : RPqCc.cost (Fin.init P₁) ≤ k₁ := by
    have hsplit :
        RPqCc.cost P₁ = RPqCc.cost (Fin.init P₁) + PublicCoin.depth (P₁ (Fin.last q)) := by
      simp [RPqCc.cost_eq_sum, Fin.sum_univ_castSucc, Fin.init]
    exact le_self_add.trans (hsplit ▸ hcost₁)
  have hinit₂ : RPqCc.cost (Fin.init P₂) ≤ k₂ := by
    have hsplit :
        RPqCc.cost P₂ = RPqCc.cost (Fin.init P₂) + PublicCoin.depth (P₂ (Fin.last q)) := by
      simp [RPqCc.cost_eq_sum, Fin.sum_univ_castSucc, Fin.init]
    exact le_self_add.trans (hsplit ▸ hcost₂)
  have hsup : (⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run Q x y).queries) ≤
      (k₁ : ℕ∞) + (k₂ : ℕ∞) := by
    refine iSup_le fun x => iSup_le fun y => ?_
    simp only [Q, Protocol.run_map]
    cases p.run x y <;> simp only [Bool.false_eq_true, ↓reduceIte, leafF, leafT]
    · exact hinit₁.trans le_self_add
    · exact hinit₂.trans le_add_self
  have hdep : (Q.depth : ℕ∞) ≤ ((2 * (k₁ + L) * (k₂ + L) : ℕ) : ℕ∞) := by
    simp only [Q, Protocol.depth_map]
    exact_mod_cast hp_depth.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hUcost) hVcost)
  rw [← hk₁, ← hk₂]
  calc PParRPcc.cost Q
      ≤ ((2 * (k₁ + L) * (k₂ + L) : ℕ) : ℕ∞) + ((k₁ : ℕ∞) + (k₂ : ℕ∞)) := add_le_add hdep hsup
    _ = 2 * ((k₁ : ℕ∞) + L) * ((k₂ : ℕ∞) + L) + ((k₁ : ℕ∞) + (k₂ : ℕ∞)) := by
        push_cast; ring

/-! ### Theorem 2: Total function collapse -/

private theorem isPolyLog_clog_bitString_prod :
    IsPolyLog fun n =>
      (Nat.clog 2 (Nat.clog 2 (Fintype.card (BitString n) * Fintype.card (BitString n) + 1) + 1) :
        ℕ∞) := by
  refine ⟨2, 1, fun n => ?_⟩
  have hcard : Fintype.card (BitString n) * Fintype.card (BitString n) + 1 ≤ 2 ^ (2 * n + 1) := by
    simp only [BitString.card]
    have : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    rw [this, pow_succ]
    have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
    omega
  have h1 : Nat.clog 2 (Fintype.card (BitString n) * Fintype.card (BitString n) + 1) ≤ 2 * n + 1 :=
    Nat.clog_le_of_le_pow hcard
  have h2 : Nat.clog 2 (2 * n + 2) ≤ 2 * Nat.log 2 (n + 2) := by
    have hpow : 2 * n + 2 ≤ 2 ^ (2 * Nat.log 2 (n + 2)) := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
      have hpos : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
      by_cases hlog : Nat.log 2 (n + 2) = 1
      · have hn : n + 2 < 2 ^ 2 := by rwa [hlog] at hlt
        rw [hlog]; omega
      · have hlog2 : 2 ≤ Nat.log 2 (n + 2) := by omega
        have hexp : Nat.log 2 (n + 2) + 2 ≤ 2 * Nat.log 2 (n + 2) := by omega
        have h2' : 2 * (n + 2) ≤ 2 ^ (Nat.log 2 (n + 2) + 2) := by
          rw [pow_succ']
          have : n + 2 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := hlt.le
          omega
        have h3 := h2'.trans (Nat.pow_le_pow_right (by norm_num) hexp)
        omega
    exact Nat.clog_le_of_le_pow hpow
  have h3 := (Nat.clog_mono_right 2 (Nat.add_le_add_right h1 1)).trans h2
  simpa using (Nat.cast_le (α := ℕ∞)).mpr h3

/-- **Theorem 2 (nondeterministic case)**: For total functions,
`P_‖^{NP[q]cc} = NP(q+1)^cc ∩ coNP(q+1)^cc` for every constant `q`. -/
theorem theorem2_np (q : ℕ) :
    PPar_NP_cc_total q = NP_cc_total (q + 1) ∩ coNP_cc_total (q + 1) := by
  ext F
  constructor
  · intro hF
    exact ⟨PPar_NP_cc_total_subset_NP_succ q hF, PPar_NP_cc_total_subset_coNP_succ q hF⟩
  · rintro ⟨h1, h2⟩
    exact (((h1.const_mul 2).mul h2).add (h1.add h2)).mono fun n =>
      pParNpCcComplexity_le_of_total q (F n)

/-- **Theorem 2 (randomized case)**: For total functions,
`P_‖^{RP[q]cc} = RP(q+1)^cc ∩ coRP(q+1)^cc` for every constant `q`. -/
theorem theorem2_rp (q : ℕ) :
    PPar_RP_cc_total q = RP_cc_total (q + 1) ∩ coRP_cc_total (q + 1) := by
  ext F
  constructor
  · intro hF
    exact ⟨PPar_RP_cc_total_subset_RP_succ q hF, PPar_RP_cc_total_subset_coRP_succ q hF⟩
  · rintro ⟨h1, h2⟩
    have hL := isPolyLog_clog_bitString_prod
    have hpoly : IsPolyLog fun n =>
        2 * (rpqCcComplexity (q + 1) (ofTotalComm (F n)) +
              Nat.clog 2 (Nat.clog 2 (Fintype.card (BitString n) *
                Fintype.card (BitString n) + 1) + 1)) *
            (rpqCcComplexity (q + 1) (ofTotalComm fun x y => !F n x y) +
              Nat.clog 2 (Nat.clog 2 (Fintype.card (BitString n) *
                Fintype.card (BitString n) + 1) + 1)) +
          (rpqCcComplexity (q + 1) (ofTotalComm (F n)) +
            rpqCcComplexity (q + 1) (ofTotalComm fun x y => !F n x y)) :=
      (((h1.add hL).const_mul 2).mul (h2.add hL)).add (h1.add h2)
    exact hpoly.mono fun n => pParRpCcComplexity_le_of_total q (F n)

/-- **Theorem 2 (combined statement)**: Both the nondeterministic and randomized total-function
collapses hold for every constant `q`. -/
theorem theorem2 (q : ℕ) :
    PPar_NP_cc_total q = NP_cc_total (q + 1) ∩ coNP_cc_total (q + 1) ∧
      PPar_RP_cc_total q = RP_cc_total (q + 1) ∩ coRP_cc_total (q + 1) :=
  ⟨theorem2_np q, theorem2_rp q⟩

end Papers.lipics_icalp_2020_92
