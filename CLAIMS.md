# Audit of claims and quantifiers

All identifiers have namespace `TwoSwaps`. See [Shen v1, equations (1)–(2), Definition 1.4 and §5(1)](https://arxiv.org/pdf/2612.17291v1). Definition 1.4 uses dimension 11. Section 5 asks about the corresponding neighborhood for all non-step dimensions starting at 7.

## Match to the question

| Source condition | Lean encoding and cross-check |
|---|---|
| Integer sequence and step convention | [Problem.lean](TwoSwaps/Problem.lean#L5-L72) defines `T`, `r`, `p` and `u` by integer recursion. `r_interval` proves the triangular inequalities for all $n\ge2$. `u_strict` proves strict increase. `seed` uses indices $0\le i<n$ in descending order of values. |
| Distinct sums including the empty subset | [Kernel.lean](TwoSwaps/Kernel.lean#L5-L17) defines `sums` by the exclude/include recursion starting at [0], concatenating both lists with multiplicity. `SSD` is `Nodup` on that list. `sums_perm` transports it under any permutation. |
| Erase two distinct members and insert two positive distinct integers | [Original.lean](TwoSwaps/Original.lean#L5-L56) defines `TwoReplacements` with two `erase` operations, $a<b$, $0<x<y$ and `List.Perm`. `size` proves length $n$. No bound on $x,y$ occurs here. |
| Exclude exactly the seed, even when reordered | `OriginalFeasible` excludes permutations of the seed. [`canonical`](TwoSwaps/Original.lean#L75-L108) proves an iff with [`Move`](TwoSwaps/Problem.lean#L82-L96) for every list. A single reinsertion is permitted. SSD excludes duplicating a core entry. |
| Global over all cores, with no upper cap imposed on the minimum | `AtMost H` bounds every member. `OriginalMinimum` requires feasibility at $H$ and $H\le K$ for **every** feasible $K$. [`original_minimum_iff`](TwoSwaps/Original.lean#L110-L120) proves equivalence to the search representation for all $n,H$. |

## Theorem register

| Public assertion | Kernel-checked declarations |
|---|---|
| The proposed universal statement is false | [`original_negative`](TwoSwaps/Original.lean#L122-L125), [`negativeAnswer`](TwoSwaps/Witness.lean#L50-L52). The negation is outside the quantifier over $n$. |
| Seed, non-step data and retained core at 13 | [`metadata13`](TwoSwaps/Witness.lean#L38-L44), `checkSSD_iff` and `seed_nodup`. |
| Two valid, different counterexamples at 13 | [`first13` and `second13`](TwoSwaps/Witness.lean#L46-L47), [`different13`](TwoSwaps.lean#L32-L36). `Witness` checks SSD, both new values outside the seed, actual maximum $y$ and $y<B_n$. |
| Least failure in the original domain | [`earlier` and `least_failure`](TwoSwaps/Results.lean#L70-L90). All $7\le n<13$ are covered under the non-step hypothesis. |
| 13, minimum 2567, strict cutoff 2810 | [`entries13` and `certificate13`](TwoSwaps/Certificates.lean#L8-L10), [`profile13`](TwoSwaps/Results.lean#L42-L44). |
| 14, minimum 4767, strict cutoff 5520 | [`entries14` and `certificate14`](TwoSwaps/Certificates.lean#L12-L14), [`profile14`](TwoSwaps/Results.lean#L46-L48). |
| 15, minimum 9090, strict cutoff 10846 | [`entries15` and `certificate15`](TwoSwaps/Certificates.lean#L16-L18), [`profile15`](TwoSwaps/Results.lean#L50-L52). |
| 16, minimum 17588, strict cutoff 21319 | [`entries16` and `certificate16`](TwoSwaps/Certificates.lean#L20-L22), [`profile16`](TwoSwaps/Results.lean#L54-L56). |
| Strict cutoffs and arbitrary permutations in all four rows | [`classification` and `original_minima`](TwoSwaps.lean#L8-L30). For **every** list, eligibility with height strictly below $B_n$ is equivalent to being a permutation of a listed result. No classification at equality is asserted. |
| Fixed substitution succeeds for 13 through 19, with 17 the sole step there | [`shift_success`](TwoSwaps/Family.lean#L11-L14), [`shift_range` and `shift_nonsteps`](TwoSwaps/Family.lean#L90-L103). `ShiftWorks` includes the full `Witness` predicate. |
| Fixed substitution fails from 20 onward | [`shift_failure`](TwoSwaps/Family.lean#L77-L88) checks 20 by kernel reduction. [`offsetData`, `retained`, `add_back` and `permanent_obstruction`](TwoSwaps/Family.lean#L22-L75) give the two offset sums and difference 568 for every $n\ge21$. |

## Why the computations are proofs

[`centered`, `bit_diff`, `checkSSD_iff` and `obstructions`](TwoSwaps/Kernel.lean#L52-L100) connect exact natural-number bit operations to list predicates. [`covered`, `bit_exceptions`, `scanned` and `exhaustive`](TwoSwaps/Exhaust.lean#L32-L100) certify the pruning and coverage of every candidate. [`profile_of_check`](TwoSwaps/Results.lean#L14-L40) checks both directions, including positive witnesses, the minimum and the strict cutoff. No list of winners is accepted on trust.

The [audit](Audit.lean) covers 60 theorems and 43 definitions or abbreviations. The [clean run](verification.txt) used a Git archive of [proof commit f5b4f91](https://github.com/QingCaiA/conway-guy-two-swaps/commit/f5b4f915fa7dc4a0d262cd705dc017c043a59b6f), with no project build cache. Only `propext`, `Classical.choice` and `Quot.sound` occur in the union. The audit and fresh replay are complementary. Literature and priority judgments are historical assessments outside the mathematical theorem register.
