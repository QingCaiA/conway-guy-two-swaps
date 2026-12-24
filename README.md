# Two replacements in Conway–Guy sets

**Literature update · 24 December 2026.** [Henry Chan Jung](https://doi.org/10.5281/zenodo.25101201) reported both dimension-13 replacements and the minimum height 2567 in an earlier registration. [Shen, v3, Theorem 6.7](https://arxiv.org/pdf/2612.17291v3#page=16) attributes this minimum to Jung. Here the dimension-13 calculation verifies that result. The archive also checks every deletion pair in dimensions 14–16. The word “first” refers to the least dimension.

**The answer to Le Shen's question in [§5(1) of arXiv:2612.17291v1](https://arxiv.org/pdf/2612.17291v1#page=8) is no.** The first failure in the proposed range is dimension 13. Its minimum is **2567** versus the proposed **2810**.

[中文说明](README.zh-CN.md) · [Statement audit](CLAIMS.md) · [Priority review](PRIORITY.md) · [Clean check log](verification.txt)

## The question

A list is sum-distinct (SSD) when all its subsets of positions have different sums, including the empty subset. Its height is its largest element. Use Shen's equations (1)–(2). With $T(s)=(s-1)(s-2)/2+2$, for $n\ge2$ choose $s\ge2$ with $T(s)\le n<T(s+1)$ and put $p(n)=n-s$. Set $u_0=0$, $u_1=1$ and $u_n=2u_{n-1}-u_{p(n)}$.

$$
S_n=\{u_n-u_i:0\le i<n\},\qquad
B_n=(u_n-u_{n-1})+(u_n-u_{n-2}).
$$

Delete any two elements $a<b$ of $S_n$, insert positive integers $x<y$ and allow any permutation. Reinserting one deleted element is allowed. Exclude the seed itself. Among SSD results let $M_n$ be the minimum height. The question asks whether $M_n=B_n$ for **every** $n\ge7$ with $p(n)\ne p(n-1)$. There is no constraint on the order of subset sums or on the sizes of the insertions.

This local result leaves unrestricted minima untouched. Shen's Theorem 1.3 fixes the two smallest elements as the deletions. The examples below delete a different pair.

## A counterexample and its context

At $n=13$, $p(12)=6$ and $p(13)=7$. The seed in increasing order is

$$
\{1120,1690,1975,2123,2200,2240,2260,2271,2277,2280,2282,2283,2284\}.
$$

Keep all but $2282,2284$. Insert $1999,2567$. The new list is SSD and has height $2567<1120+1690$. A second choice is $1997,2569$.

**Complete classification strictly below the proposed height**, up to permutation. Each row lists every possible move.

| $n$ | $B_n$ | Delete | $M_n$ | All possible insertion pairs below $B_n$ |
|---:|---:|---|---:|---|
| 13 | 2810 | 2282, 2284 | 2567 | (1999, 2567) or (1997, 2569) |
| 14 | 5520 | 4482, 4484 | 4767 | (4199, 4767) |
| 15 | 10846 | 8805, 8807 | 9090 | (8522, 9090) |
| 16 | 21319 | 17303, 17305 | 17588 | (17020, 17588) |

For all earlier non-step dimensions in the question the proposed equality holds. This rechecks the smaller cases discussed by Shen.

## How far does one substitution persist?

For $n\ge13$ make the prescribed substitution

$$
\{u_n-2,u_n\}\ \longrightarrow\ \{u_n-285,u_n+283\}.
$$

The resulting list is SSD **if and only if** $13\le n\le19$. Throughout that interval it has height $u_n+283<B_n$. The sole step there is $n=17$. Thus the same substitution gives further counterexamples at 18 and 19. No optimality at 17, 18 or 19 is claimed.

At 20 Lean detects a collision directly. For every $n\ge21$, take two groups of offsets from the retained core, reflected by $t\mapsto u_n-t$.

| Offsets $t$ | Sum before reflection |
|---|---:|
| 13, 161, 2284, 4484, 8807, 17305, 34301, 68008, 134852 | 270215 |
| 1, 7, 24, 44, 84, 309, 594, 1164, 267420 | 269647 |

Equal group sizes make the difference of reflected sums independent of $n$. Its magnitude 568 equals the gap between the inserted numbers, forcing a collision. This obstruction applies to the displayed substitution only.

## Proof strategy

The list `sums` keeps multiplicities. A recursively computed integer encodes all signed differences of two subset sums with a central offset. Lean proves the meaning of every bit in both directions. Given a core with nonnegative difference mask $D$, any legal pair must avoid its set bits at $x,y,y-x,x+y$. The search skips intervals of forbidden $x$ and checks every possible $y$ in each remaining row by bit operations. Only the restored pair and the stated exceptions may escape. A separate positive test proves each exception works. A height below $B_n$ necessarily has $y<B_n$, so the finite negative test also bounds the unbounded minimization.

The signed-mask and row method follows [Shen, §4](https://arxiv.org/html/2612.17291v1#S4). This repository supplies its own Lean implementation with interval skipping, explicit exception tables and a proof connecting the reduced representation to arbitrary permutations.

## Reproduce

Use [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) with its bundled Lake and Std. No external Lean packages are required. With that toolchain on the path, in a clean checkout run

```sh
python verify.py
```

The wrapper needs Python 3.9+ and its standard library. It reports source hashes, screens the proof files, checks audit coverage and rejects unexpected axioms. The direct proof commands are

```sh
lean --version
lake --version
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v TwoSwaps
```

The [clean transcript](verification.txt) records the checked files, tool versions, exits and axiom set. The finite certificates use `decide +kernel`. No external solver or native decision oracle is trusted. `leanchecker --fresh` replays the module and its imports in an empty Lean kernel environment. It uses Lean's kernel implementation.

## Scope and credit

The problem, notation, signed-mask strategy and earlier dimensions come from [Le Shen's preprint](https://arxiv.org/abs/2612.17291v1) and [proof project](https://github.com/s17765152890-gif/conway-guy-rigidity). See the [dated comparison](PRIORITY.md) for related constructions and search limitations. No worldwide priority claim is made. This is a machine-checked research note prepared with OpenAI Codex. It has not been peer reviewed.
