**English** · [简体中文](README-cn.md)

# Dilogarithm values and Catalan’s constant in Lean 4

For which algebraic numbers $`z`$ is the dilogarithm $`\operatorname{Li}_2(z)`$ transcendental? When can several such values satisfy a polynomial relation involving $`\pi`$, logarithms of primes, or Catalan’s constant?

Inspired by OpenAI’s December 2026 work on [arithmetic tensor geometry][atg] and [algebraic relations among periods][periods], Li2Transcendental formalizes these questions in Lean 4. It classifies all algebraic arguments for which the dilogarithm is transcendental and gives an exact independence criterion for families of rational arguments. The proofs use the [OpenAI Lean library][oai] to express dilogarithms as periods and study how they can vary while preserving polynomial relations.

## Main results

Write $`L`$ for the [dilogarithm](Li2Project/Analysis/Series.lean) and $`G`$ for [Catalan’s constant](Li2Project/Statements.lean). Their series representations are

```math
\begin{gathered}
L(z)=\operatorname{Li}_2(z)=\sum_{n=1}^{\infty}\frac{z^n}{n^2}\quad (\lvert z\rvert\le 1),\\[4pt]
G=\sum_{m=0}^{\infty}\frac{(-1)^m}{(2m+1)^2}.
\end{gathered}
```

The [Lean definition](Li2Project/Analysis/Basic.lean) uses a double integral outside the cut $`[1,\infty)`$ and sets $`L(1)=\pi^2/6`$. For real $`x\gt 1`$, the results apply separately to the [lower and upper boundary values](Li2Project/Analysis/Branch.lean), called `li2` and `upper` in Lean.

Algebraic independence is over the field $`\overline{\mathbb Q}`$ of algebraic numbers. For an infinite family, this means that every finite subfamily is algebraically independent.

| Result | Lean proof |
| --- | --- |
| For algebraic $`z`$, the number $`L(z)`$ is transcendental exactly when $`z\ne 0`$. | [`t1_iff`](Li2Project/Dilog/Single.lean) · [`li2_algebraic_iff`](Li2Project/Dilog/Single.lean) · [`upper_algebraic_iff`](Li2Project/Dilog/Single.lean) |
| For algebraic $`z`$, $`\pi`$ and $`L(z)`$ are algebraically independent exactly when $`z\notin\lbrace 0,1,-1\rbrace`$. | [`t2_iff`](Li2Project/Dilog/Algebraic.lean) · [`pi_li2_algebraic_iff`](Li2Project/Dilog/Algebraic.lean) · [`pi_upper_algebraic_iff`](Li2Project/Dilog/Algebraic.lean) |
| The numbers $`\pi`$, $`\log p`$ for every prime $`p`$, and $`L(1/p)`$ for every odd prime $`p`$ are jointly algebraically independent. The family remains independent after adjoining $`G`$. | [`t3`](Li2Project/Dilog/Family.lean) · [`joint_independent`](Li2Project/Dilog/Joint.lean) |
| $`\pi`$ and $`G`$ are algebraically independent. In particular, $`G`$ is transcendental. | [Dirichlet proof](Li2Project/Catalan/Dirichlet.lean) · [Symmetric paths](Li2Project/Catalan/Symmetric.lean) |

**Why restrict $`L(1/p)`$ to odd primes?** By the second result, $`\pi`$ and $`L(1/2)`$ are algebraically independent. The third family already contains $`\log 2`$, so adjoining $`L(1/2)`$ introduces a [polynomial relation](Li2Project/Analysis/Special.lean).

```math
L(1/2)=\frac{\pi^2}{12}-\frac{(\log 2)^2}{2}.
```

### A criterion for rational arguments

For $`q\in\mathbb Q`$, let $`v_p(q)`$ be the exponent of the prime $`p`$ in its factorization, with $`v_p(0)=0`$ by convention. Associate to $`q`$ a [vector](Li2Project/Arithmetic/Symbol.lean) indexed by ordered pairs of primes $`(r,p)`$.

```math
s(q)_{r,p}=v_r(q)v_p(1-q)-v_p(q)v_r(1-q).
```

For any family $`(q_j)_{j\in J}`$ of rational numbers, the values $`L(q_j)`$ together with $`\pi`$, $`G`$ and all prime logarithms are [algebraically independent](Li2Project/Dilog/Rank.lean) if and only if the vectors $`s(q_j)`$ are linearly independent over $`\mathbb Q`$. Let $`F`$ be the field generated over $`\overline{\mathbb Q}`$ by $`\pi`$, $`G`$ and all prime logarithms. The transcendence degree over $`F`$ after adjoining the dilogarithms is the rank of the family of vectors.

```math
\operatorname{trdeg}_{F} F\bigl(L(q_j)\mid j\in J\bigr)
=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{s(q_j)\mid j\in J\}.
```

For a [single rational argument](Li2Project/Dilog/SymbolZero.lean), $`L(q)`$ belongs to $`F`$ if and only if $`q\in\lbrace 0,1,-1,1/2,2\rbrace`$. At every other rational argument, $`L(q)`$ is transcendental over $`F`$.

## Catalan’s constant and prior work

The transcendence of $`G`$ and its algebraic independence from $`\pi`$ both predate this project. [OpenAI][irrational] proved that $`G`$ is irrational. [Dave Goel][goel] obtained both stronger results in Theorem 1.1 of his preprint on primitive Dirichlet $`L`$-values.

Under the hypotheses in Section 3 of their preprint, [twinheterodox][paths] gave a proof using paths from $`-1`$ to $`i`$. [Li Xiang][xiang] formalized a larger algebraically independent family containing $`\pi`$ and $`G=\beta(2)`$ in [FourRows-Lean][fourrows].

This project gives two Lean proofs of the independence of $`\pi`$ and $`G`$.

**Dirichlet values.** The [short proof](Li2Project/Catalan/Dirichlet.lean) identifies the real series for $`G`$ with $`L(2,\chi_{-4})`$, where $`\chi_{-4}`$ is the primitive character modulo $`4`$. By [OpenAI’s theorem][dirichlet] on Dirichlet $`L`$-values, this value is transcendental over a field containing $`\pi`$. Together with the transcendence of $`\pi`$, this proves the claim.

**Symmetric paths.** The [second proof](Li2Project/Catalan/SymmetricPaths.lean) uses two paths from $`-i`$ to $`i`$, one on each side of the origin. Adding their iterated integrals cancels the logarithmic terms and isolates the period

```math
2\bigl(L(i)-L(-i)\bigr)=4iG.
```

A [2-adic Kummer argument](Li2Project/Catalan/Orbit.lean) produces an arithmetic action that fixes the $`\pi`$ coordinate and translates the $`G`$ coordinate by a nonzero step $`c`$. By the [period orbit theorem][periods], a polynomial relation $`P(\pi,G)=0`$ would then give $`P(\pi,G-nc)=0`$ for every integer $`n\ge 0`$. Thus $`P(\pi,Y)`$ has infinitely many distinct roots and must vanish identically. Since $`\pi`$ is transcendental, every coefficient of $`P`$ vanishes.

In the [relative Čech cohomology formulation](Li2Project/Catalan/CechOrbit.lean), the relative complex and the Tate summand give the same period matrix as the path construction. This equality lets us apply the same arithmetic action. For background on the geometry of polylogarithms, see [Dupont and Fresán][polylog].

This project was completed with the assistance of GPT-6.3-Astra.

## Build and test

The build used [Lean 4.34.1](lean-toolchain) and the Mathlib v4.34.1 revision pinned in [`lake-manifest.json`](lake-manifest.json). The precompiled Mathlib modules came from the [official Mathlib cache][mathlib-cache] (`https://cache.mathlib.org/mathlib4-master`).

We compiled the required [OpenAI Lean modules][oai] (`OAI`) locally from source. To reduce memory use during compilation, we applied [FourRows-Lean’s source transformations][adapt] to ten files in a separate copy of `OAI`.

Run the commands from the repository root.

<details>
<summary>Prepare dependencies for the first build</summary>

On Linux, install Git, Python 3.10 or later, and [Elan][elan]. Fetch the two required source trees from OpenAI’s repository.

```sh
git clone --filter=blob:none --no-checkout https://github.com/openai/math.git .lake/upstream/math
git -C .lake/upstream/math sparse-checkout init --cone
git -C .lake/upstream/math sparse-checkout set lean/OAI/NumberTheory/Transcendence lean/OAI/NumberTheory/Approximation
git -C .lake/upstream/math switch --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
```

Run the FourRows-Lean source exporter on the OpenAI checkout above.

```sh
git clone --no-checkout https://github.com/lixiang90/FourRows-Lean.git .lake/reference/FourRows-Lean
git -C .lake/reference/FourRows-Lean switch --detach 1ceb706016af0a764a3441417a2f0d84ed5b5110
python3 -I -B .lake/reference/FourRows-Lean/prepare.py .lake/upstream/math
```

Copy the original sources first, then overlay the exported Lean files. This preserves the additional modules used by this project. Fetch the Mathlib cache.

```sh
mkdir -p .lake/upstream/low-memory/OAI/NumberTheory
cp -R .lake/upstream/math/lean/OAI/NumberTheory/Transcendence .lake/upstream/low-memory/OAI/NumberTheory/
cp -R .lake/upstream/math/lean/OAI/NumberTheory/Approximation .lake/upstream/low-memory/OAI/NumberTheory/
cp -R .lake/reference/FourRows-Lean/OAI .lake/upstream/low-memory/
lake exe cache get
```

</details>

After preparing the dependencies, choose a build target. Running `lake build` builds the full library by default.

| Purpose | Command |
| --- | --- |
| Build only the symmetric path proof for Catalan’s constant | `lake build Li2Project.Catalan.Symmetric` |
| Use all results in the main table | `lake build Li2Project.Core` |
| Use the rational symbol criterion and the relative transcendence degree formula | `lake build Li2Project.Dilog.Rank` |
| Use the full library, including the relative Čech model and extended families | `lake build Li2Project.Main` |

The first build compiles the `OAI` modules required by the target. On a machine with limited memory, you can limit concurrency as shown below. These commands build the full library and check the public interface, theorem statements and both formulations of the path argument.

```sh
LEAN_NUM_THREADS=1 lake build Li2Project.Main
lake env lean -j1 -DautoImplicit=false LocalLi2/CoreSmoke.lean
lake env lean -j1 -DautoImplicit=false LocalLi2/MainSmoke.lean
lake env lean -j1 -DautoImplicit=false LocalLi2/Audit.lean
lake env lean -j1 -DautoImplicit=false LocalLi2/SymmetricAudit.lean
lake env lean -j1 -DautoImplicit=false LocalLi2/RelativeAudit.lean
```

To reproduce all 68 checks, including the five above, run this command after building `Li2Project.Main`. It checks each `.lean` file in [`LocalLi2/`](LocalLi2/) in a separate Lean process.

```sh
printf '%s\0' LocalLi2/*.lean | lake env xargs -0 -n 1 lean -j1 -DautoImplicit=false
```

Start your Lean file with `module` and import [`Li2Project.Core`](Li2Project/Core.lean) to use the [main statements](Li2Project/Statements.lean) without loading the implementations of the upstream proofs. `T1Iff` and `T2Iff` give the two classifications for each boundary value. The sufficient conditions are also available as separate theorems. [`t1`](Li2Project/Dilog/Single.lean) applies to nonzero algebraic numbers, [`t2`](Li2Project/Dilog/Pair.lean) to rational arguments outside the three exceptions, and [`t2_algebraic`](Li2Project/Dilog/Algebraic.lean) extends the latter to algebraic arguments.

```lean
module

import Li2Project.Core

open Li2Project

example : T1Iff := t1_iff
example : T2Iff := t2_iff
example : T3 := t3
example : AlgebraicIndependent (algebraicClosure ℚ ℂ) joint := joint_independent
example : T4 := t4
example : T4 := t4_symmetric
example : Transcendental ℚ catalan := catalan_transcendental
```

### Verification results

- For all ten modified `OAI` files, the SHA-256 hashes of the original and modified sources matched the values recorded in FourRows-Lean’s [`prepare.py`][prepare] (three files) and [`adapt/proofs.json`][proof-hashes] (seven files).
- In a fresh directory, we compiled all 206 `Li2Project` modules from source, including `Li2Project.Core` and `Li2Project.Main`. We reused the Mathlib cache and the locally compiled `OAI` modules.
- All [68 Lean checks](LocalLi2/) passed, including the [examples above](LocalLi2/CoreSmoke.lean) and the [public interface checks for the full library](LocalLi2/MainSmoke.lean).
- The [main audit](LocalLi2/Audit.lean) recorded 3,770 `OAI` modules and no `FourRows` modules among the imports of `Li2Project.Main`. It checked the axiom dependencies of all 2,936 local declarations, including 2,288 theorems. The audit and all 467 `#print axioms` reports found only `propext`, `Classical.choice` and `Quot.sound`.
- The [dependency audit](LocalLi2/SymmetricAudit.lean) confirmed that the symmetric path proof is independent of the Dirichlet argument and imports none of the ten modified `OAI` modules.

## References

1. OpenAI. [*Arithmetic tensor geometry*][atg]. OpenAI Math Release, preprint, 11 December 2026.
2. OpenAI. [*Monodromy and algebraic relations among periods*][periods]. OpenAI Math Release, preprint, 11 December 2026.
3. Clément Dupont and Javier Fresán. [*A construction of the polylogarithm motive*][polylog]. *Épijournal de Géométrie Algébrique* **9** (2025), article 3. [doi:10.46298/epiga.2025.11558](https://doi.org/10.46298/epiga.2025.11558).
4. OpenAI. [*Catalan's constant is irrational*][irrational]. OpenAI Math Release, preprint, 24 September 2026.
5. Dave Goel. [*Catalan's Constant and Its Cousins Are Transcendental*][goel]. Preprint, Hexagon 2612.01631v1 (2026), Theorem 1.1.
6. twinheterodox. [*Even Dirichlet beta values and odd zeta values from paths between −1 and i*][paths]. Preprint, Hexagon 2612.01661v1 (2026), Theorem 1 and Section 3.
7. Li Xiang. [*Joint algebraic independence of Gamma values, prime logarithms, odd zeta and even beta values*][xiang]. Preprint, arXiv:2612.21001 (2026), Theorem 1.1. [FourRows-Lean][fourrows].

## License

The original code and documentation in this repository are available under the [MIT License](LICENSE). Third-party sources and dependencies retain their respective licenses.

[atg]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
[periods]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf
[polylog]: https://epiga.episciences.org/15277
[irrational]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Catalans-constant-is-irrational-September-24-2026/paper.pdf
[goel]: https://hexagonmath.org/2612.01631v1
[paths]: https://hexagonmath.org/2612.01661v1
[xiang]: https://arxiv.org/abs/2612.21001
[fourrows]: https://github.com/lixiang90/FourRows-Lean/tree/1ceb706016af0a764a3441417a2f0d84ed5b5110
[mathlib-cache]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Cache/README.md
[adapt]: https://github.com/lixiang90/FourRows-Lean/blob/1ceb706016af0a764a3441417a2f0d84ed5b5110/vendor/README.md
[prepare]: https://github.com/lixiang90/FourRows-Lean/blob/1ceb706016af0a764a3441417a2f0d84ed5b5110/prepare.py#L17-L25
[proof-hashes]: https://github.com/lixiang90/FourRows-Lean/blob/1ceb706016af0a764a3441417a2f0d84ed5b5110/adapt/proofs.json
[oai]: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence
[dirichlet]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/CommonPeriodFields.lean#L413-L416
[elan]: https://github.com/leanprover/elan
