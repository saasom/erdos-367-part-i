# Erdős 367(i) and radicals of consecutive products

Fix a positive integer $k$. For $n\ge1$, let $P=\prod_{j=0}^{k-1}(n+j)$ and let
$D=\prod_{j=0}^{k-1}B_2(n+j)$, where $B_2(m)$ retains the full power of each
prime dividing $m$ at least twice. The [solution](Erdos367Solution.lean)
proves that **one function** $e_k:\mathbb N\to\mathbb R$ tending to zero
satisfies $D\le n^{2+e_k(n)}$ eventually. This answers the first question
in [Erdős problem 367](https://www.erdosproblems.com/367). The second
question asks for a bound by a constant times $n^2$ and lies outside this result.

| Compared theorem | Conclusion |
|---|---|
| [GeneralK.radical_consecutive_product_lower](Erdos367Solution.lean#L97) | $\operatorname{rad}(P)\ge e^{-A} n^{k-1-\varepsilon}$ for every $n\ge1$ |
| [GeneralK.radLB](Erdos367Solution.lean#L106) | LeanPool's hypothesis for every $k\ge1$ |
| [Erdos367.powerful_part_product_effective_upper](Erdos367Solution.lean#L216) | $D\le e^{2(k\log k+A)} n^{2+2\varepsilon}$ for every $n\ge1$ |
| [Erdos367.erdos_367.parts.i](Erdos367Solution.lean#L249) | The exact little-$o$ statement from Formal Conjectures |

## The extra factor at infinity

Write $f(X)=\prod_{0\le j<k}(X+j)$. This polynomial is monic with distinct
rational roots. Its homogenization to degree $k+1$ is
$Y\prod_{0\le j<k}(X+jY)$. The new factor gives a simple zero at infinity
and leaves the value at $(n,1)$ equal to $P$. For any $\varepsilon>0$ set

$$
\delta=\min(\varepsilon,1),\qquad
A=(k+1)\left(1+\log\sum_i|f_i|\right)
R(k+1,\lceil 1/\delta\rceil).
$$

Here $f_i$ are the coefficients and $R$ is the explicit function
[granvilleCutoff](Erdos367Challenge.lean#L40). The constants are
noncomputable real expressions in Lean. Their magnitude makes numerical use impractical.

The imported [additive Granville theorem](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Solution.lean#L24)
bounds $(d-2-\delta)H$ by the log radical plus the additive loss. At $(n,1)$,
$H=\log n\ge0$. Choosing $d=k+1$ gives the coefficient $k-1-\delta$.
Replacing $\delta$ by $\varepsilon$ on the left can only decrease it.
Exponentiation gives the first result, even at $k=1$ or $n=1$.

## Combining prime exponents

The two products $D$ and $B_2(P)$ can differ. For $2,3,4$ the first equals
$4$ and the second equals $8$. For each prime, the sum of the exponents
retained in the individual terms is bounded by the exponent retained
after multiplication. Hence $D\mid B_2(P)$. Every exponent $v\ge2$
satisfies $v\le2(v-1)$, so

$$
D\le B_2(P)\le (P/\operatorname{rad}P)^2.
$$

Since $n+j\le kn$, we have $P\le (kn)^k$. Substitution gives the
effective upper bound in the table.

For $n\ge2$ take $e_k(n)=\max(0,\log D/\log n-2)$, and set it to zero
at $0$ and $1$. This gives the claimed inequality for every $n\ge2$.
Given $c>0$, take $\varepsilon=c/4$. The contribution $2\varepsilon$
is $c/2$, and the log of the fixed multiplier divided by $\log n$ is
eventually at most $c/2$. Thus $0\le e_k(n)\le c$ eventually. The witness
itself is independent of $c$.

## Sources and scope

* Erdős and Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980), p. 68, is the source cited for [367](https://www.erdosproblems.com/367). Erdős's 1975 Manitoba conference paper, published in 1976, is cited for the [related question 935](https://www.erdosproblems.com/935) about the powerful part of the whole product.
* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/eef6dee9d889a551dba1d506a43599ff56dd5291/FormalConjectures/ErdosProblems/367.lean#L38-L52) supplies the definition of B and the exact statement of part (i). Copyright 2026 The Formal Conjectures Authors. We use Mathlib imports, omit the project attributes and provide the proof.
* [LeanPool](https://github.com/LeanPool/lean-pool/blob/fbb27e23342654e4b57c75774aead12609682c8d/LeanPool/Erdos367/GeneralKUpperBound.lean) supplies the definitions of rad, F and RadLB and a conditional bound for $B_2(P)$. Copyright (c) 2026 Scott D. Hughes. All rights reserved. Both sources are Apache-2.0. The present proof discharges RadLB and handles the passage to $D$ by valuations.
* [All935](https://github.com/steven-khimba/open-math-agents/blob/664375fa9f0f4bbfc7c2a5c54caa1a6a4270cef3/research/Erdos935/All935.lean#L14-L21) uses polynomial covering and abc for the eventual estimate on $B_2(P)$ when $k=\ell+1\ge2$. Its estimate with arbitrary positive slack would also suffice for the logarithmic construction using $D\le B_2(P)$ and the elementary length-one bound $B_2(n)\le n$. This repository does not import that proof. No claim of priority is made.

### Relation to abc

For positive coprime $a,b$ with $a+b=c$, the squarefree cubic
$XY(X-Y)$ at $(c,a)$ has value $abc$ and height $\log c$ for the point.
The same imported estimate gives
$(1-\delta)\log c<\log\operatorname{rad}(abc)+3(1+\log 2)R(3,\lceil1/\delta\rceil)$.
Putting $\delta=\eta/(1+\eta)$ gives the usual exponent $1+\eta$ after
rearrangement. This comparison explains the abc connection. The Lean
proof here applies the general squarefree theorem directly to the block.

[Granville (1998)](https://doi.org/10.1155/S1073792898000592) gives classical background.
OpenAI's [The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
treats abc in Theorem A and moving binary forms over number fields in Theorem B.
The imported rational bound specifies its error using a coefficient sum.
Its Lean proof draws on Witt-ring methods and the one-target obstruction
from [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).
No abc assumption appears in the theorems here. See [formalization.yaml](formalization.yaml)
for exact revisions and credit.

## Checking

Lean 4.35.0 and the [Lake manifest](lake-manifest.json) pin the build.

~~~sh
lake --wfail build
lake build Erdos367Challenge
lake --wfail build Erdos367Compare
lake env lean -DwarningAsError=true -DautoImplicit=false --stdin <<'LEAN'
import Erdos367Audit
run_meta Erdos367.Audit.sweep
LEAN
~~~

The default targets are the solution and [audit](Erdos367Audit.lean).
The [Mathlib-only challenge](Erdos367Challenge.lean) has four intentional
placeholders and is built separately. [Compare](Erdos367Compare.lean)
reads its compiled declarations as data. The recursive audit permits only
propext, Classical.choice and Quot.sound. [comparator.json](comparator.json)
lists all four theorems for the [manual workflow](.github/workflows/palomar-preflight.yml).

Author and responsible maintainer — Sigurd Høystad. AI collaborators — Gemini Neon and GPT-6.3 Astra.
Licensed under [Apache-2.0](LICENSE).
