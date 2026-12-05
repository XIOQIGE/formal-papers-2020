module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lewis Nkenyereye, S. M. Riazul Islam,
   Mahmud Hossain, M. Abdullah-Al-Wadud, Atif Alamri, "Fog based Secure Framework for Personal
   Health Records Systems", arXiv:2011.06211, https://arxiv.org/abs/2011.06211. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06211.Protocol

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Correctness and Fine-Grained Access Control of the PHR CP-ABE Protocol

This module proves the algebraic correctness equations and access-control properties of
Nkenyereye et al., *Fog based Secure Framework for Personal Health Records Systems*
(`arXiv:2011.06211`, Sections 4.3 and 5.1, `paper.md:180-248`):

* **Equation (5) (`computeFvk_eq`, `paper.md:218-224`)**: verification-key pairing cancellation
  `F_{v_k} = e(C_{v_k}, H(v_k) · E) / e(C'_{v_k}, h₂) = e(g₁, g₁)^{r · q_{v_k}(0)}`.
* **Recursive `DecryptNode`** (`decryptNode_eq_some_of_satisfies`,
  `decryptNode_eq_none_of_not_satisfies`, `decryptNode_isSome_iff_satisfies`,
  `paper.md:195-208,248`): leaf blinding cancellation and bottom-up Lagrange interpolation in
  the exponent recover `e(g₁, g₁)^{r · q_R(0)}` whenever the user's attribute set satisfies
  the access tree, and return `none` (`⊥`) otherwise.
* **Equation (6) (`recoverKey_repaired_eq`, `paper.md:229-235`)**: under the BSW repair
  `D = (g₁^α · g₁^r)^{1/β₁}`, `e(C₁, D) / e(g₁, g₁)^{rs} = e(g₁, g₁)^{αs} = K`.
* **End-to-end decryption and access control** (`decrypt_eq_some_symmetricKey`,
  `decrypt_honest_signed_eq_some`, `decrypt_isSome_iff`, `decrypt_mono_attrs`,
  `paper.md:182-248`): complete characterization of when decryption recovers `K` versus returns
  `none` (`⊥`), wired directly to `Cslib.Crypto.Signature.Scheme.Correct`.

## Main results

* `Papers.arxiv_2011_06211.computeFvk_eq`
* `Papers.arxiv_2011_06211.decryptNode_leaf_eq_some`
* `Papers.arxiv_2011_06211.decryptNode_eq_some_of_satisfies`
* `Papers.arxiv_2011_06211.decryptNode_eq_none_of_not_satisfies`
* `Papers.arxiv_2011_06211.decryptNode_isSome_iff_satisfies`
* `Papers.arxiv_2011_06211.recoverKey_repaired_eq`
* `Papers.arxiv_2011_06211.decrypt_eq_some_symmetricKey`
* `Papers.arxiv_2011_06211.decrypt_honest_signed_eq_some`
* `Papers.arxiv_2011_06211.decrypt_isSome_iff`
* `Papers.arxiv_2011_06211.decrypt_mono_attrs`
-/

public section

namespace Papers.arxiv_2011_06211

open Polynomial

section PrivateHelpers

private theorem length_filterMap_eq_card_filter {α β : Type*} (l : List α) (f : α → Option β) :
    (l.filterMap f).length =
      (Finset.univ.filter fun i : Fin l.length => (f (l.get i)).isSome).card := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      rw [Finset.card_filter]
      change (List.filterMap f (hd :: tl)).length =
        ∑ i : Fin (tl.length + 1), if (f ((hd :: tl).get i)).isSome then 1 else 0
      rw [Fin.sum_univ_succ]
      rw [Finset.card_filter] at ih
      cases hhd : f hd with
      | none =>
          simp [hhd, ih]
      | some b =>
          simp [hhd, ih, Nat.add_comm]

private theorem sublist_map_fst_filterMap {α β γ : Type*} (l : List (α × β))
    (f : β → Option γ) :
    ((l.filterMap fun c => (f c.2).map fun v => (c.1, v)).map Prod.fst).Sublist
      (l.map Prod.fst) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      cases h : f hd.2 with
      | none =>
          simp only [List.filterMap_cons, h, Option.map_none, List.map_cons]
          exact List.Sublist.cons _ ih
      | some v =>
          simp only [List.filterMap_cons, h, Option.map_some, List.map_cons]
          exact List.Sublist.cons_cons _ ih

private theorem exists_sub_card_ge_iff {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (k : ℕ) :
    (∃ sub : Finset ι, k ≤ sub.card ∧ ∀ i ∈ sub, P i) ↔
      k ≤ (Finset.univ.filter P).card := by
  constructor
  · rintro ⟨sub, hcard, hP⟩
    have hsub : sub ⊆ Finset.univ.filter P := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hP i hi⟩
    exact le_trans hcard (Finset.card_le_card hsub)
  · intro hle
    exact ⟨Finset.univ.filter P, hle, fun i hi => (Finset.mem_filter.mp hi).2⟩

end PrivateHelpers

section EquationFiveAndLeaf

variable {p : ℕ} {G₁ G₂ Attr VK Time : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]

/-- **Equation (5) (`paper.md:218-224`)**: under repaired `setup` (`h₂ = g₁^{β₂}` with `β₂ ≠ 0`),
`E = g₁^{r / β₂}`, `C_{v_k} = h₂^{q_{v_k}(0)}`, and `C'_{v_k} = H(v_k)^{q_{v_k}(0)}`, the
verification-key pairing quotient satisfies `F_{v_k} = e(g₁, g₁)^{r · q_{v_k}(0)}`. -/
theorem computeFvk_eq (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r qVK0 : ZMod p) (rAttr : Attr → ZMod p) (vk : VK) :
    computeFvk bp (setup bp sec hashAttr hashVK).1
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr).E
        (gpow p (setup bp sec hashAttr hashVK).1.h₂ qVK0)
        (gpow p ((setup bp sec hashAttr hashVK).1.hashVK vk) qVK0) vk =
      gpow p (bp.pair bp.gen bp.gen) (r * qVK0) := by
  rw [computeFvk_eq_div]
  simp only [setup_fst_h₂, setup_fst_hashVK, setup_snd_β₂, keyGen_E]
  rw [bp.pair_mul_right,
    bp.pair_gpow_left (gpow p bp.gen sec.β₂) (hashVK vk) qVK0,
    bp.pair_gpow_left (hashVK vk) (gpow p bp.gen sec.β₂) qVK0,
    bp.pair_symm (hashVK vk) (gpow p bp.gen sec.β₂)]
  have hcancel :
      gpow p (bp.pair (gpow p bp.gen sec.β₂) (hashVK vk)) qVK0 *
          bp.pair (gpow p (gpow p bp.gen sec.β₂) qVK0) (gpow p bp.gen (r / sec.β₂)) /
        gpow p (bp.pair (gpow p bp.gen sec.β₂) (hashVK vk)) qVK0 =
      bp.pair (gpow p (gpow p bp.gen sec.β₂) qVK0) (gpow p bp.gen (r / sec.β₂)) := by
    rw [mul_div_cancel_left]
  rw [hcancel, ← gpow_mul (bp.pow_prime_eq_one_G₁ _), bp.bilinear]
  congr 1
  have hβ₂ : sec.β₂ ≠ 0 := sec.β₂_ne_zero
  field_simp [hβ₂]

/-- Leaf `DecryptNode` correctness (`paper.md:152,172-173,196-197`): for an authorized attribute
`attr ∈ attrs`, the per-attribute blinding exponent `rAttr attr` cancels via pairing symmetry,
recovering `e(g₁, g₁)^{r · q_y(0)}`. -/
theorem decryptNode_leaf_eq_some [DecidableEq Attr]
    (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p)
    (attr : Attr) (poly : (ZMod p)[X]) (hattr : attr ∈ attrs) :
    decryptNode bp
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        (encryptTree bp (setup bp sec hashAttr hashVK).1 (.leaf attr poly)) =
      some (gpow p (bp.pair bp.gen bp.gen) (r * poly.eval 0)) := by
  rw [encryptTree_leaf, decryptNode_leaf]
  simp only [keyGen_attrs, hattr, ↓reduceIte, keyGen_D_attr, keyGen_D_attr', setup_fst_hashAttr]
  congr 1
  rw [bp.pair_mul_left, bp.bilinear, bp.bilinear, bp.bilinear, bp.pair_symm (hashAttr attr)]
  rw [mul_comm (rAttr attr) (poly.eval 0), mul_div_cancel_right]

/-- Leaf `DecryptNode` rejection: if `attr ∉ attrs`, `decryptNode` outputs `none` (`⊥`). -/
theorem decryptNode_leaf_eq_none [DecidableEq Attr]
    (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p)
    (attr : Attr) (poly : (ZMod p)[X]) (hattr : attr ∉ attrs) :
    decryptNode bp
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        (encryptTree bp (setup bp sec hashAttr hashVK).1 (.leaf attr poly)) = none := by
  rw [encryptTree_leaf, decryptNode_leaf]
  simp only [keyGen_attrs, hattr, ↓reduceIte]

end EquationFiveAndLeaf

section DecryptNodeInduction

variable {p : ℕ} {G₁ G₂ Attr VK Time : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]
  [DecidableEq Attr]

private theorem decryptNode_encryptTree_aux (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p) :
    ∀ (st : ShareTree p Attr), st.Valid →
      (st.toAccessTree.Satisfies attrs →
        decryptNode bp
            (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
              attrs validTimes r rAttr)
            (encryptTree bp (setup bp sec hashAttr hashVK).1 st) =
          some (gpow p (bp.pair bp.gen bp.gen) (r * st.rootSecret))) ∧
      (¬ st.toAccessTree.Satisfies attrs →
        decryptNode bp
            (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
              attrs validTimes r rAttr)
            (encryptTree bp (setup bp sec hashAttr hashVK).1 st) = none)
  | .leaf attr poly, _ => by
      constructor
      · intro hsat
        rw [ShareTree.toAccessTree_leaf, AccessTree.satisfies_leaf_iff] at hsat
        rw [ShareTree.rootSecret_leaf]
        exact decryptNode_leaf_eq_some bp sec hashAttr hashVK attrs validTimes r rAttr attr poly
          hsat
      · intro hunsat
        rw [ShareTree.toAccessTree_leaf, AccessTree.satisfies_leaf_iff] at hunsat
        exact decryptNode_leaf_eq_none bp sec hashAttr hashVK attrs validTimes r rAttr attr poly
          hunsat
  | .gate k poly children, hval => by
      classical
      rw [ShareTree.valid_gate_iff] at hval
      rcases hval with ⟨hk1, hkn, hnodup, hdeg, hchildren⟩
      set pk := (setup bp sec hashAttr hashVK).1
      set mk := (setup bp sec hashAttr hashVK).2
      set sk := keyGen bp pk mk attrs validTimes r rAttr
      have hih : ∀ c ∈ children,
          (c.2.toAccessTree.Satisfies attrs →
            decryptNode bp sk (encryptTree bp pk c.2) =
              some (gpow p (bp.pair bp.gen bp.gen) (r * c.2.rootSecret))) ∧
          (¬ c.2.toAccessTree.Satisfies attrs →
            decryptNode bp sk (encryptTree bp pk c.2) = none) :=
        fun c hc => decryptNode_encryptTree_aux bp sec hashAttr hashVK attrs validTimes r rAttr
          c.2 (hchildren c hc).1
      have hisSome : ∀ c ∈ children,
          (decryptNode bp sk (encryptTree bp pk c.2)).isSome ↔
            c.2.toAccessTree.Satisfies attrs := by
        intro c hc
        by_cases hsat : c.2.toAccessTree.Satisfies attrs
        · simp [(hih c hc).1 hsat, hsat]
        · simp [(hih c hc).2 hsat, hsat]
      set results : List (ZMod p × G₂) :=
        (children.map fun c => (c.1, encryptTree bp pk c.2)).filterMap
          fun c => (decryptNode bp sk c.2).map fun val => (c.1, val)
      have hres_eq :
          results =
            children.filterMap fun c =>
              (decryptNode bp sk (encryptTree bp pk c.2)).map fun val => (c.1, val) := by
        simp only [results, List.filterMap_map, Function.comp_def]
      have hlen_eq :
          results.length =
            (Finset.univ.filter fun i : Fin children.length =>
              (children.get i).2.toAccessTree.Satisfies attrs).card := by
        rw [hres_eq, length_filterMap_eq_card_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_map]
        exact hisSome _ (List.get_mem _ _)
      have hsat_iff :
          (ShareTree.gate k poly children).toAccessTree.Satisfies attrs ↔
            k ≤ results.length := by
        rw [ShareTree.toAccessTree_gate, AccessTree.satisfies_gate_iff, hlen_eq]
        set mapped := children.map fun (c : ZMod p × ShareTree p Attr) => (c.1, c.2.toAccessTree)
        have hcard_eq :
            (Finset.univ.filter fun i : Fin mapped.length =>
              (mapped.get i).2.Satisfies attrs).card =
            (Finset.univ.filter fun i : Fin children.length =>
              (children.get i).2.toAccessTree.Satisfies attrs).card := by
          refine Finset.card_bij
            (fun i _ => ⟨i.1, by simpa [mapped] using i.2⟩)
            (fun i hi => ?_) (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simpa [mapped] using hi
          · refine ⟨⟨j.1, by simp [mapped]⟩, ?_, by ext; rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa [mapped] using hj
        rw [exists_sub_card_ge_iff, hcard_eq]
      constructor
      · intro hsat
        have hlen : k ≤ results.length := hsat_iff.mp hsat
        rw [encryptTree_gate, decryptNode_gate, ShareTree.rootSecret_gate]
        have hres_nodup : (results.map Prod.fst).Nodup := by
          rw [hres_eq]
          exact hnodup.sublist
            (sublist_map_fst_filterMap children fun t => decryptNode bp sk (encryptTree bp pk t))
        have hvals : ∀ rv ∈ results,
            rv.2 = gpow p (gpow p (bp.pair bp.gen bp.gen) r) (poly.eval rv.1) := by
          intro rv hrv
          rw [hres_eq, List.mem_filterMap] at hrv
          rcases hrv with ⟨c, hc, hopt⟩
          cases hdec : decryptNode bp sk (encryptTree bp pk c.2) with
          | none => simp [hdec] at hopt
          | some val =>
              simp only [hdec, Option.map_some, Option.some.injEq] at hopt
              have hcsat : c.2.toAccessTree.Satisfies attrs :=
                (hisSome c hc).mp (by simp [hdec])
              have hval_eq := (hih c hc).1 hcsat
              rw [hdec, Option.some.injEq] at hval_eq
              rw [← hopt, hval_eq, (hchildren c hc).2,
                ← gpow_mul (bp.pow_prime_eq_one_G₂ _)]
        have hbase_pow : (gpow p (bp.pair bp.gen bp.gen) r) ^ p = 1 :=
          bp.pow_prime_eq_one_G₂ _
        have hcomb := lagrangeCombineShares_reconstruct hbase_pow hlen hdeg hres_nodup hvals
        rw [← gpow_mul (bp.pow_prime_eq_one_G₂ _)] at hcomb
        exact hcomb
      · intro hunsat
        have hlt : results.length < k := not_le.mp (mt hsat_iff.mpr hunsat)
        rw [encryptTree_gate, decryptNode_gate]
        exact lagrangeCombineShares_eq_none hlt
termination_by st => sizeOf st
decreasing_by
  have h1 : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
  have h2 : sizeOf c.2 < sizeOf c := by cases c; simp
  simp only [ShareTree.gate.sizeOf_spec]
  omega

/-- **Recursive `DecryptNode` completeness (`paper.md:195-208`)**: for any valid top-down Shamir
`ShareTree` and any authorized attribute set `attrs` satisfying `st.toAccessTree`, `decryptNode`
recovers `e(g₁, g₁)^{r · q_R(0)}`. -/
theorem decryptNode_eq_some_of_satisfies (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p)
    {st : ShareTree p Attr} (hval : st.Valid) (hsat : st.toAccessTree.Satisfies attrs) :
    decryptNode bp
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        (encryptTree bp (setup bp sec hashAttr hashVK).1 st) =
      some (gpow p (bp.pair bp.gen bp.gen) (r * st.rootSecret)) :=
  (decryptNode_encryptTree_aux bp sec hashAttr hashVK attrs validTimes r rAttr st hval).1 hsat

/-- **Recursive `DecryptNode` soundness (`paper.md:248`)**: whenever `attrs` does not satisfy
`st.toAccessTree`, `decryptNode` returns `none` (`⊥`). -/
theorem decryptNode_eq_none_of_not_satisfies (bp : BilinearPairing p G₁ G₂)
    (sec : SetupSecrets p) (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p)
    {st : ShareTree p Attr} (hval : st.Valid) (hunsat : ¬ st.toAccessTree.Satisfies attrs) :
    decryptNode bp
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        (encryptTree bp (setup bp sec hashAttr hashVK).1 st) = none :=
  (decryptNode_encryptTree_aux bp sec hashAttr hashVK attrs validTimes r rAttr st hval).2 hunsat

/-- Exact iff characterization of `DecryptNode` success in terms of access-tree satisfaction. -/
theorem decryptNode_isSome_iff_satisfies (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r : ZMod p) (rAttr : Attr → ZMod p)
    {st : ShareTree p Attr} (hval : st.Valid) :
    (decryptNode bp
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        (encryptTree bp (setup bp sec hashAttr hashVK).1 st)).isSome ↔
      st.toAccessTree.Satisfies attrs := by
  by_cases hsat : st.toAccessTree.Satisfies attrs
  · have h :=
      decryptNode_eq_some_of_satisfies bp sec hashAttr hashVK attrs validTimes r rAttr hval hsat
    simp [h, hsat]
  · have h :=
      decryptNode_eq_none_of_not_satisfies bp sec hashAttr hashVK attrs validTimes r rAttr hval hsat
    simp [h, hsat]

end DecryptNodeInduction

section EquationSixAndEndToEnd

/-- **Repaired Equation (6) (`paper.md:229-235`)**: with repaired BSW key component
`D = (g₁^α · g₁^r)^{1/β₁}`, `C₁ = h₁^s = g₁^{β₁ s}`, and `A = e(g₁, g₁)^{rs}`,
`e(C₁, D) / A = e(g₁, g₁)^{αs} = K`. -/
theorem recoverKey_repaired_eq {p : ℕ} {G₁ G₂ Attr VK Time : Type*}
    [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]
    (bp : BilinearPairing p G₁ G₂) (sec : SetupSecrets p)
    (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time)
    (r s : ZMod p) (rAttr : Attr → ZMod p) :
    recoverKey bp
        (gpow p (setup bp sec hashAttr hashVK).1.h₁ s)
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr).D
        (gpow p (bp.pair bp.gen bp.gen) (r * s)) =
      symmetricKey (setup bp sec hashAttr hashVK).1 s := by
  rw [recoverKey_eq_div, setup_fst_h₁, keyGen_D_eq_gpow, symmetricKey_setup,
    ← gpow_mul (bp.pow_prime_eq_one_G₁ _), bp.bilinear,
    ← gpow_sub (bp.pow_prime_eq_one_G₂ _)]
  congr 1
  have hβ₁ : sec.β₁ ≠ 0 := sec.β₁_ne_zero
  field_simp [hβ₁]
  ring

variable {p : ℕ} {G₁ G₂ Attr VK SignSK Sig Time : Type}
  [Fact p.Prime] [CommGroup G₁] [CommGroup G₂] [DecidableEq Attr] [DecidableEq Time]

/-- **End-to-End Protocol Decryption Correctness (Algorithms 1–4, `paper.md:182-236`)**:
given valid signature verification, a current time in `validTimes`, a valid top-down Shamir
`ShareTree` `st` coupled with `v_k` via a degree-`≤ 1` top-level polynomial `qTop` with
`qTop.eval 0 = s`, and an authorized attribute set `attrs` satisfying `st.toAccessTree`,
Algorithm 4 recovers the exact symmetric key `K = e(g₁, g₁)^{αs}`. -/
theorem decrypt_eq_some_symmetricKey (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (sec : SetupSecrets p) (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time) (r s : ZMod p) (rAttr : Attr → ZMod p)
    (vk : VK) (σ : Sig) (currentTime : Time)
    (idxRoot idxVK : ZMod p) (hne : idxRoot ≠ idxVK)
    (qTop : (ZMod p)[X]) (hqTop_deg : qTop.degree < 2) (hqTop_zero : qTop.eval 0 = s)
    (st : ShareTree p Attr) (hval : st.Valid) (hroot : st.rootSecret = qTop.eval idxRoot)
    (hsig : sigScheme.verify vk
      (encryptBody bp (setup bp sec hashAttr hashVK).1 vk s (qTop.eval idxVK) idxRoot idxVK st)
      σ = true)
    (htime : currentTime ∈ validTimes)
    (hsat : st.toAccessTree.Satisfies attrs) :
    decrypt bp sigScheme (setup bp sec hashAttr hashVK).1
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        ⟨encryptBody bp (setup bp sec hashAttr hashVK).1 vk s (qTop.eval idxVK) idxRoot idxVK st,
          vk, σ⟩
        currentTime =
      some (symmetricKey (setup bp sec hashAttr hashVK).1 s) := by
  have hnode :=
    decryptNode_eq_some_of_satisfies bp sec hashAttr hashVK attrs validTimes r rAttr hval hsat
  rw [decrypt_eq_some_of_valid bp sigScheme _ _ _ currentTime hsig
    (by simpa only [keyGen_validTimes] using htime)
    (by simpa only [encryptBody_tree] using hnode)]
  congr 1
  simp only [encryptBody_C₁, encryptBody_C_vk, encryptBody_C_vk', encryptBody_idxRoot,
    encryptBody_idxVK]
  have hfvk := computeFvk_eq bp sec hashAttr hashVK attrs validTimes r (qTop.eval idxVK) rAttr vk
  rw [hfvk, hroot, gpow_mul (bp.pow_prime_eq_one_G₂ _), gpow_mul (bp.pow_prime_eq_one_G₂ _)]
  have hcomb := combineRootAndVK_reconstruct hne hqTop_deg (bp.pow_prime_eq_one_G₂
    (gpow p (bp.pair bp.gen bp.gen) r))
  rw [hcomb, hqTop_zero, ← gpow_mul (bp.pow_prime_eq_one_G₂ _)]
  exact recoverKey_repaired_eq bp sec hashAttr hashVK attrs validTimes r s rAttr

/-- **End-to-End Honest-Execution Correctness with `Cslib.Crypto.Signature.Scheme.Correct`**:
if the digital signature scheme is correct (`sigScheme.Correct`), `(vk, skSig)` is drawn from
`sigScheme.keyGen`, and `σ` is drawn from `sigScheme.sign skSig body`, then authorized PHR
decryption succeeds and recovers `K = e(g₁, g₁)^{αs}`. -/
theorem decrypt_honest_signed_eq_some (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (hcorr : sigScheme.Correct)
    (sec : SetupSecrets p) (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time) (r s : ZMod p) (rAttr : Attr → ZMod p)
    (vk : VK) (skSig : SignSK) (σ : Sig) (currentTime : Time)
    (idxRoot idxVK : ZMod p) (hne : idxRoot ≠ idxVK)
    (qTop : (ZMod p)[X]) (hqTop_deg : qTop.degree < 2) (hqTop_zero : qTop.eval 0 = s)
    (st : ShareTree p Attr) (hval : st.Valid) (hroot : st.rootSecret = qTop.eval idxRoot)
    (hkeys : (vk, skSig) ∈ (Cslib.ProbComp.eval sigScheme.keyGen).support)
    (hsig : σ ∈ (Cslib.ProbComp.eval (sigScheme.sign skSig
      (encryptBody bp (setup bp sec hashAttr hashVK).1 vk s (qTop.eval idxVK)
        idxRoot idxVK st))).support)
    (htime : currentTime ∈ validTimes)
    (hsat : st.toAccessTree.Satisfies attrs) :
    decrypt bp sigScheme (setup bp sec hashAttr hashVK).1
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        ⟨encryptBody bp (setup bp sec hashAttr hashVK).1 vk s (qTop.eval idxVK) idxRoot idxVK st,
          vk, σ⟩
        currentTime =
      some (symmetricKey (setup bp sec hashAttr hashVK).1 s) :=
  decrypt_eq_some_symmetricKey bp sigScheme sec hashAttr hashVK attrs validTimes r s rAttr
    vk σ currentTime idxRoot idxVK hne qTop hqTop_deg hqTop_zero st hval hroot
    (hcorr (vk, skSig) hkeys _ σ hsig) htime hsat

/-- **End-to-End Access-Control Soundness (§5.1, `paper.md:248`)**: whenever the user's attribute
set `attrs` does not satisfy `st.toAccessTree`, decryption outputs `none` (`⊥`). -/
theorem decrypt_eq_none_of_not_satisfies (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (sec : SetupSecrets p) (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time) (r s qVK0 : ZMod p) (rAttr : Attr → ZMod p)
    (vk : VK) (σ : Sig) (currentTime : Time) (idxRoot idxVK : ZMod p)
    (st : ShareTree p Attr) (hval : st.Valid) (hunsat : ¬ st.toAccessTree.Satisfies attrs) :
    decrypt bp sigScheme (setup bp sec hashAttr hashVK).1
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        ⟨encryptBody bp (setup bp sec hashAttr hashVK).1 vk s qVK0 idxRoot idxVK st, vk, σ⟩
        currentTime = none := by
  exact decrypt_eq_none_of_decryptNode_none bp sigScheme _ _ _ currentTime
    (by
      simpa only [encryptBody_tree] using
        decryptNode_eq_none_of_not_satisfies bp sec hashAttr hashVK attrs validTimes r rAttr
          hval hunsat)

/-- **Exact Characterization of Authorized Decryption (§5.1, `paper.md:242-248`)**: decryption
returns `some _` if and only if the digital signature verifies, the access time lies in
`validTimes`, and the user's attribute set satisfies the policy tree `st.toAccessTree`. -/
theorem decrypt_isSome_iff (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (sec : SetupSecrets p) (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    (attrs : Finset Attr) (validTimes : Finset Time) (r s qVK0 : ZMod p) (rAttr : Attr → ZMod p)
    (vk : VK) (σ : Sig) (currentTime : Time) (idxRoot idxVK : ZMod p)
    (st : ShareTree p Attr) (hval : st.Valid) :
    (decrypt bp sigScheme (setup bp sec hashAttr hashVK).1
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs validTimes r rAttr)
        ⟨encryptBody bp (setup bp sec hashAttr hashVK).1 vk s qVK0 idxRoot idxVK st, vk, σ⟩
        currentTime).isSome ↔
      sigScheme.verify vk
          (encryptBody bp (setup bp sec hashAttr hashVK).1 vk s qVK0 idxRoot idxVK st) σ = true ∧
        currentTime ∈ validTimes ∧ st.toAccessTree.Satisfies attrs := by
  by_cases hsig : sigScheme.verify vk
      (encryptBody bp (setup bp sec hashAttr hashVK).1 vk s qVK0 idxRoot idxVK st) σ = true
  · by_cases htime : currentTime ∈ validTimes
    · by_cases hsat : st.toAccessTree.Satisfies attrs
      · have hnode :=
          decryptNode_eq_some_of_satisfies bp sec hashAttr hashVK attrs validTimes r rAttr
            hval hsat
        rw [decrypt_eq_some_of_valid bp sigScheme _ _ _ currentTime hsig
          (by simpa only [keyGen_validTimes] using htime)
          (by simpa only [encryptBody_tree] using hnode)]
        simp [hsig, htime, hsat]
      · rw [decrypt_eq_none_of_not_satisfies bp sigScheme sec hashAttr hashVK attrs validTimes
          r s qVK0 rAttr vk σ currentTime idxRoot idxVK st hval hsat]
        simp [hsat]
    · rw [decrypt_eq_none_of_not_mem_validTimes bp sigScheme _ _ _ currentTime
        (by simpa only [keyGen_validTimes] using htime)]
      simp [htime]
  · have hfalse : sigScheme.verify vk
        (encryptBody bp (setup bp sec hashAttr hashVK).1 vk s qVK0 idxRoot idxVK st) σ = false :=
      Bool.eq_false_iff.mpr hsig
    rw [decrypt_eq_none_of_verify_false bp sigScheme _ _ _ currentTime hfalse]
    simp [hsig]

/-- **Monotonicity of Authorized Decryption**: if `attrs₁ ⊆ attrs₂` and `attrs₁` satisfies the
access tree, then a user holding `attrs₂` (with any fresh randomizers `r₂, rAttr₂`) also recovers
the exact symmetric key `K = e(g₁, g₁)^{αs}`. -/
theorem decrypt_mono_attrs (bp : BilinearPairing p G₁ G₂)
    (sigScheme : Cslib.Crypto.Signature.Scheme VK SignSK (CiphertextBody p G₁ Attr) Sig)
    (sec : SetupSecrets p) (hashAttr : Attr → G₁) (hashVK : VK → G₁)
    {attrs₁ attrs₂ : Finset Attr} (hsub : attrs₁ ⊆ attrs₂)
    (validTimes : Finset Time) (r₂ s : ZMod p) (rAttr₂ : Attr → ZMod p)
    (vk : VK) (σ : Sig) (currentTime : Time)
    (idxRoot idxVK : ZMod p) (hne : idxRoot ≠ idxVK)
    (qTop : (ZMod p)[X]) (hqTop_deg : qTop.degree < 2) (hqTop_zero : qTop.eval 0 = s)
    (st : ShareTree p Attr) (hval : st.Valid) (hroot : st.rootSecret = qTop.eval idxRoot)
    (hsig : sigScheme.verify vk
      (encryptBody bp (setup bp sec hashAttr hashVK).1 vk s (qTop.eval idxVK) idxRoot idxVK st)
      σ = true)
    (htime : currentTime ∈ validTimes)
    (hsat₁ : st.toAccessTree.Satisfies attrs₁) :
    decrypt bp sigScheme (setup bp sec hashAttr hashVK).1
        (keyGen bp (setup bp sec hashAttr hashVK).1 (setup bp sec hashAttr hashVK).2
          attrs₂ validTimes r₂ rAttr₂)
        ⟨encryptBody bp (setup bp sec hashAttr hashVK).1 vk s (qTop.eval idxVK) idxRoot idxVK st,
          vk, σ⟩
        currentTime =
      some (symmetricKey (setup bp sec hashAttr hashVK).1 s) :=
  decrypt_eq_some_symmetricKey bp sigScheme sec hashAttr hashVK attrs₂ validTimes r₂ s rAttr₂
    vk σ currentTime idxRoot idxVK hne qTop hqTop_deg hqTop_zero st hval hroot hsig htime
    (st.toAccessTree.satisfies_mono hsub hsat₁)

end EquationSixAndEndToEnd

end Papers.arxiv_2011_06211
