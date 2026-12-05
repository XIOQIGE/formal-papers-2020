# Formalization of arXiv:2012.12017 — *On the structure of the $h$-fold sumsets*

Lean 4 (`v4.36.0`) formalization of:

> Jun-Yu Zhou and Quan-Hui Yang, *"On the structure of the $h$-fold sumsets"*, *Comptes Rendus. Mathématique*, 359(5), 625–628 (2021), DOI: `10.5802/crmath.191`, arXiv:2012.12017v1 (`main.tex`).

## File Layout

All public declarations reside in `namespace Papers.arxiv_2012_12017`.

- `Papers/arxiv_2012_12017/Defs.lean` — General `Set ℤ` and computable `Finset ℤ` representation counts $r_{A,h}(n)$ and frequent sumsets $(hA)^{(t)}$, Lemma 2.1, the explicit bijection between nondecreasing $h$-term representations and bounded coefficient $k$-tuples, and the threshold parameters `Nat.zhouYangBound` ($h_t$) and `Int.zhouYangPivot` ($c'_t$).
- `Papers/arxiv_2012_12017/Diophantine.lean` — Lemma 2.4 and its exact threshold sharpness on nonnegative integer solutions to $a_1 x + a_2 y = n$, multivariate Bézout and modular residue-shift reduction, and the two-generator spacing bound.
- `Papers/arxiv_2012_12017/StructureTheorem.lean` — Lemma 2.2, Lemma 2.3, Theorem 1.1 (in strengthened nonempty-interval `Finset ℤ`, verbatim `Finset ℤ`, and `Set ℤ` forms), Nathanson's Theorems A and B, and Wu–Chen–Chen's theorem.
- `Papers/arxiv_2012_12017/Optimality.lean` — Remark 1.1 on the extremal family $A = \{0, n, n + 1\}$ ($n \ge 3$): exact determination $c_t = t n (n + 1) - 2 n$, upper bound $((h_t - 1)A)^{(t)} \subseteq [0, t n (n + 1) - 2(n + 1)]$, concrete witness at $n = 3, t = 1$ under the empty-interval convention, and sharp optimality requiring central-interval nonemptiness $c_t \le h a_k - d_t$.

## Source-to-Lean Correspondence

All declarations below are inside `namespace Papers.arxiv_2012_12017`.

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Representation function $r_{A,h}(n)$ and $(hA)^{(t)}$ (Sec. 1, lines 90–97) | `Set.nondecSumReps`, `Set.nsmulRepCount`, `Set.frequentNsmul`, `Finset.nondecSumReps`, `Finset.nsmulRepCount`, `Finset.frequentNsmul` |
| Nathanson's Theorem A (Sec. 1, lines 81–85) | `Finset.exists_nsmul_decomp_nathanson`, `Set.exists_nsmul_decomp_nathanson` |
| Wu–Chen–Chen linear bound (Sec. 1, lines 86–87) | `Finset.exists_nsmul_decomp_wuChenChen` |
| Nathanson's Theorem B (Sec. 1, lines 102–107) | `Finset.exists_frequentNsmul_decomp_nathanson`, `Set.exists_frequentNsmul_decomp_nathanson` |
| **Theorem 1.1** (Eq. (1.1), lines 110–128) | `Finset.exists_frequentNsmul_decomp_nonempty_Icc`, `Finset.exists_frequentNsmul_decomp`, `Set.exists_frequentNsmul_decomp` |
| **Remark 1.1** (lines 129–130, 408–455) | `Int.eq_left_endpoint_of_consecutiveTriple_decomp`, `Finset.frequentNsmul_consecutiveTriple_pred_subset_Icc`, `Set.frequentNsmul_consecutiveTriple_pred_subset_Icc`, `Int.exists_consecutiveTriple_three_one_decomp_pred`, `Set.exists_consecutiveTriple_three_one_decomp_pred`, `Finset.not_exists_frequentNsmul_decomp_pred_zhouYangBound`, `Set.not_exists_frequentNsmul_decomp_pred_zhouYangBound` |
| **Lemma 2.1** (lines 137–140) | `Set.frequentNsmul_add_subset`, `Finset.frequentNsmul_add_subset` |
| **Lemma 2.2** (lines 142–193) | `Int.exists_injective_coeffTuples_of_mem_Ioo`, `Finset.Icc_zhouYangPivot_subset_frequentNsmul`, `Set.Icc_zhouYangPivot_subset_frequentNsmul` |
| **Lemma 2.3** (lines 196–223) | `Finset.zhouYangPivot_mem_frequentNsmul_succ`, `Set.zhouYangPivot_mem_frequentNsmul_succ` |
| **Lemma 2.4** (Eq. (2.1), lines 225–262) | `Int.exists_injective_nonneg_linear_sols`, `Int.le_encard_nonnegLinearPairSols_of_gt`, `Int.encard_nonnegLinearPairSols_threshold`, `Int.not_le_encard_nonnegLinearPairSols_threshold`, `Int.not_exists_injective_nonneg_linear_sols_threshold`, `Int.exists_pos_int_lt_encard_nonnegLinearPairSols` |

## Formalization Notes

### Note 1: Implicit Central-Interval Nonemptiness in Remark 1.1

1. **Exact Source Location**:
   `main.tex`, Section 1, Remark 1.1 (lines 129–130) and Section 3, *Proof of Remark 1.1* (lines 408–455, specifically line 454: *"Therefore, (1.1) cannot hold for $h = h_t - 1$, and so Theorem 1.1 is optimal."*).

2. **Mathematical Explanation of the Convention**:
   Throughout the paper, discrete integer intervals follow the standard set-theoretic convention $[u, v] = \{x \in \mathbb{Z} : u \le x \le v\}$, which equals $\emptyset$ whenever $u > v$ (for instance, Theorem 1.1 relies on $[0, c_t - 2] = \emptyset$ when $c_t \in \{0, 1\}$ and $[0, d_t - 2] = \emptyset$ when $d_t \in \{0, 1\}$).

   For $n \ge 3$, $A = \{0, n, n + 1\}$ ($k = 2$, $a_2 = n + 1$), and $t \ge 1$, the two intermediate claims proved in lines 413–453 are **mathematically true**:
   - Any asymptotic decomposition $(h A)^{(t)} = C_t \cup [c_t, h (n + 1) - d_t] \cup (h (n + 1) - D_t)$ with $C_t \subseteq [0, c_t - 2]$ and $D_t \subseteq [0, d_t - 2]$ holding for all $h \ge h_t = t(n + 1) - 2$ forces $c_t = t n (n + 1) - 2 n$ (`Int.eq_left_endpoint_of_consecutiveTriple_decomp`).
   - At $h = h_t - 1 = t(n + 1) - 3$, every element of $((h_t - 1)A)^{(t)}$ lies in $[0, t n (n + 1) - 2(n + 1)] = [0, c_t - 2]$ (`Finset.frequentNsmul_consecutiveTriple_pred_subset_Icc` and `Set.frequentNsmul_consecutiveTriple_pred_subset_Icc`).

   However, line 454 concludes directly from $((h_t - 1)A)^{(t)} \subseteq [0, c_t - 2]$ that equation (1.1) cannot hold at $h = h_t - 1$. Without requiring the central interval $[c_t, h a_k - d_t]$ to be nonempty ($c_t \le h a_k - d_t$, which holds automatically for all $h \ge h_t$ in Theorem 1.1 via lines 270–276), this conclusion does not follow because $(h_t - 1) a_k - d_t < c_t$ causes $[c_t, (h_t - 1) a_k - d_t]$ to collapse to the empty set $\emptyset$, allowing $((h_t - 1)A)^{(t)} \subseteq [0, c_t - 2]$ to equal $C_t$.

   Concretely, let $n = 3$ and $t = 1$, so $A = \{0, 3, 4\}$, $a_2 = 4$, $h_1 = 1 \cdot 4 - 2 = 2$, and $h_1 - 1 = 1$. Choose:
   $$c_1 = 6, \qquad d_1 = 0, \qquad C_1 = \{0, 3, 4\} \subseteq [0, 4] = [0, c_1 - 2], \qquad D_1 = \emptyset \subseteq [0, -2] = [0, d_1 - 2].$$
   Then $\{4 h\} - D_1 = \emptyset$, and for **every** $h \ge 1 = h_1 - 1$,
   $$(h A)^{(1)} = h \cdot \{0, 3, 4\} = \{0, 3, 4\} \cup [6, 4 h] = C_1 \cup [c_1, 4 h - d_1] \cup (4 h - D_1),$$
   because at $h = 1$ the central interval $[6, 4]$ is empty and $1 \cdot \{0, 3, 4\} = \{0, 3, 4\} = C_1$, while for $h \ge 2$ we have $h \cdot \{0, 3, 4\} = \{0, 3, 4\} \cup [6, 4 h]$.

   *(Note: In the abstract on line 59, $(h a_{k-1} - D_t)$ is a typographical slip for $(h a_k - D_t)$; the formal statement in Theorem 1.1 (Eq. (1.1), line 125) correctly writes $(h a_k - D_t)$.)*

3. **Concrete Witness Under Empty-Interval Convention**:
   In `Papers/arxiv_2012_12017/Optimality.lean`:
   - `Int.exists_consecutiveTriple_three_one_decomp_pred` (`Finset ℤ` formulation)
   - `Set.exists_consecutiveTriple_three_one_decomp_pred` (`Set ℤ` formulation)

   Both theorems verify all original hypotheses ($3 \le 3$, $0 < 1$, $a_0 = 0$, strict monotonicity of $A = \{0, 3, 4\}$, and $\gcd(A) = 1$) together with the existence of $(c_1, d_1, C_1, D_1) = (6, 0, \{0, 3, 4\}, \emptyset)$ satisfying equation (1.1) for every $h \ge h_1 - 1 = 1$.

4. **Sharp Optimality with Central-Interval Nonemptiness**:
   - In `Papers/arxiv_2012_12017/StructureTheorem.lean`: `Finset.exists_frequentNsmul_decomp_nonempty_Icc` proves that the decomposition produced by Theorem 1.1 satisfies the central-interval nonemptiness condition $c_t \le h a_k - d_t$ for all $h \ge h_t$ (alongside the verbatim statements `Finset.exists_frequentNsmul_decomp` and `Set.exists_frequentNsmul_decomp`).
   - In `Papers/arxiv_2012_12017/Optimality.lean`: `Finset.not_exists_frequentNsmul_decomp_pred_zhouYangBound` and `Set.not_exists_frequentNsmul_decomp_pred_zhouYangBound` prove for all $n \ge 3$ and $t \ge 1$ that no tuple $(c_t, d_t, C_t, D_t)$ can satisfy equation (1.1) with nonempty central interval $c_t \le h a_k - d_t$ for all $h \ge h_t - 1$.

## Source & Attribution

- **Source paper**: Jun-Yu Zhou and Quan-Hui Yang, *"On the structure of the $h$-fold sumsets"*, *Comptes Rendus. Mathématique*, 359(5), 625–628 (2021).
- **Identifiers**: arXiv:`2012.12017v1` (submitted 2020-12-22), DOI:`10.5802/crmath.191`.
- **Source license**: `CC0-1.0` ([Creative Commons Zero v1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/)).
- **Formalization license**: `Apache-2.0` (verified in Lean 4 `v4.36.0` under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`).
