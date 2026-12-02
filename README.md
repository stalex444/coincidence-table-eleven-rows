# The coincidence count against (4/β)ⁿ for the eleven polynomials of a published table

Author: Stephanie Alexander (ORCID [0009-0003-7727-2565](https://orcid.org/0009-0003-7727-2565)).

Kernel-checked, in Lean 4 + Mathlib. For a polynomial `f ∈ ℤ[X]` and `n ∈ ℕ`, let `Zₙ(f)` be the number of
pairs `(i, j)` of words of length `n` in the letters 0, 1 such that `f` divides `∑ₖ (iₖ − jₖ) Xᵏ` in `ℤ[X]`.
This repository proves, for each of the eleven polynomials of a published table, how `Zₙ(f)` compares with
`(4/β)ⁿ`, where `β` is the positive root of `f`: for five of them `Zₙ(f) < (4/β)ⁿ` for every `n ≥ 1`, and
for the other six `(4/β)ⁿ < Zₙ(f)` for some `n ≥ 1`. It compares exactly one statement (that of
`Challenge.lean`, which the registry's Comparator checks against `Solution.lean`).

## The compared statement (namespace `CoincidenceTable`)

The definition, carried by `Challenge.lean` (`CoincidenceCount.ZnOf`):

```lean
noncomputable def ZnOf (f : ℤ[X]) (n : ℕ) : ℕ :=
  Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
    f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)}
```

`eleven_rows` — for every linearly ordered field `K`:

* for each `f` of the first group, every positive root `β` of `f` in `K` and every `n ≥ 1` satisfy
  `Zₙ(f) < (4/β)ⁿ`. The first group: `X⁴ − X³ − X² + X − 1`, `X⁴ − X³ + X² − X − 1`, `X⁴ − X² − 1`,
  `X⁴ − X − 1`, `X⁴ + X³ − X² − X − 1`;
* for each `f` of the second group, every positive root `β` of `f` in `K` has some `n ≥ 1` with
  `(4/β)ⁿ < Zₙ(f)`. The second group: `X² − X − 1`, `X³ − X² − X − 1`, `X⁴ − X³ − X² − X − 1`,
  `X³ − X² − 1`, `X³ − X − 1`, `X⁴ − X³ − 1`.

It is one theorem, a conjunction of eleven clauses. The eleven polynomials are the rows of Table 1 of
Akiyama, Feng, Kempton and Persson (2020), whose caption is "Lower bounds for all hyperbolic β of degree 2,
3 and 4". The first group is the five rows that the table labels "not Pisot"; the second group is the six
that it labels "Pisot". The theorem does not itself say which polynomials are Pisot: the labels are the
table's.

Each clause speaks of "every positive root of `f` in `K`". That names at most one element of `K`
(`CoincidenceCount.eleven_pos_root_unique`), and in `ℝ` it names exactly one
(`CoincidenceCount.eleven_pos_real_root_exists`). Both are proved in the repository and not compared.

## Where the comparison comes from

For `0 < λ < 1`, Lemma 2.3(b) of Feng and Wang (2004), taken with `α = 2`, reads: if
`(2λ)ⁿ < 2⁻ⁿ ∑ₖ |A_{n,k}|²` for some `n ≥ 1`, then the density of the Bernoulli convolution `ν_λ`, if it
exists, is not in `L²`. Here the `A_{n,k}` are the classes of words of length `n` with equal value
`j₀ + j₁λ + ⋯ + j_{n−1}λⁿ⁻¹`. For `λ = 1/β` and `f` the minimal polynomial of `β`, the sum is `Zₙ(f)` (reverse
the words) and the inequality is `(4/β)ⁿ < Zₙ(f)`. Read through that identification, the compared
statement says on which rows of the table the hypothesis of the lemma, at `α = 2`, holds for some `n`,
and on which it holds for no `n ≥ 1`.

This paragraph is the motivation. Neither the lemma nor the identification is formalized (next section).

Context for the six rows of the second group (published; not formalized and not used here). Garsia (1963,
Theorem 1.2) proves that for a Pisot number `a` in `(1, 2)` the entropy `H_p(a)` of the distribution of
`±λ ± λ² ± ⋯ ± λᵖ` (`λ = 1/a`, written `β` by Garsia; independent signs with equal probabilities) grows
strictly slower than
`p log a`: "if a is a P. V. number … lim H_p(a)/p < log a". For `f` the minimal polynomial of `a`,
`Zₙ(f)/4ⁿ` is the probability that two independent such sums of length `n` coincide (reverse the words, and read a sign `±1` as `2i − 1` for a letter `i` in {0, 1}), so
`log(4ⁿ/Zₙ(f))` is the Rényi entropy of order 2 of that distribution and is at most its Shannon entropy
`Hₙ(a)`. Garsia's inequality therefore gives `(4/a)ⁿ < Zₙ(f)` for every large `n`, at each Pisot `a` in
`(1, 2)`; the positive roots of the second group all lie in `(1, 2)`. Garsia's theorem needs a Pisot number,
so it does not cover the five rows of the first group; there each row is proved by its own
finite certificate (section "The proofs").

## What is not claimed

* Nothing about a measure, a density or `L²`. Bernoulli convolutions are not defined in this repository.
  Feng and Wang's lemma is not formalized, and neither is the equality of `Zₙ(f)` with their sum
  `∑ₖ |A_{n,k}|²`. The compared statement is about the integers `Zₙ(f)` only. In particular, for the first
  group it does not say that a density exists, or that one is in `L²`: it says only that `Zₙ(f)` stays
  below `(4/β)ⁿ`.
* The theorem does not state which of the eleven polynomials are Pisot, and does not state that they are
  irreducible. `DefinitionAudit.ZnOf_minpoly` proves, for the minimal polynomial `f` over `ℤ` of an
  algebraic integer `β`, that `Zₙ(f)` is the number of pairs with `∑ₖ iₖβᵏ = ∑ₖ jₖβᵏ`; that each of the eleven
  polynomials is the minimal polynomial of its positive root is not proved here.
* No `n` is claimed to be least. The library proves the six clauses of the second group at explicit values
  of `n` (`CoincidenceCount.six_fire_at`, not compared): 497, 110, 171, 20816, 624422559675 and
  4330747877588887, in the order of the second group. Each is an upper bound for the least `n`.
  For all six the library also proves smaller explicit values (`CoincidenceCount.six_fire_at_sharp`, not
  compared): 125, 15, 13, 3541, 640049 and 708944, in the same order. These too are upper bounds for the
  least `n`.
* Nothing about other polynomials: no general theorem relating the two cases to a property of `f` is
  proved here (for the published one on the Pisot side, see the context paragraph above). The split into
  five and six is a statement about these eleven rows. Feng and Wang's Theorem 1.1 gives numbers `β`
  (largest real roots of `xᵈ − xᵈ⁻¹ − ⋯ − xᵏ − 1`, `k ≥ 3`; their `n` is this `d`), proved there (their Theorem 1.2)
  to be neither Pisot nor Salem for large `d`, for which the density, if it exists, is not in `L²`.
* Novelty of the eleven comparisons is not claimed (next section).

## What is published

* The test is published: Feng and Wang (2004), Lemma 2.3(b). They give it as a corollary of their
  Lemma 2.1, whose parts (a) and (b), they write, "are given in Peres and Solomyak [12], Theorem 1.3".
* The eleven polynomials, their labels and a number that gives each comparison are published: Akiyama,
  Feng, Kempton and Persson (2020), Table 1, column `−log λ / log β` (numerical, five decimals; read in
  the arXiv text 1801.07118v1). By the paper's Example 3.10 the table lists every hyperbolic `β` that is a
  root of a polynomial of degree 2, 3 or 4 with coefficients in {−1, 0, 1}; that the list is complete is the
  paper's statement, not this entry's. The printed entry is above 1 in the five rows labelled "not Pisot"
  (1.38670, 2.50349, 1.98480, 1.61576, 3.49147) and below 1 in the six labelled "Pisot" (0.99240, 0.96422,
  0.97333, 0.99912, 0.99999, 0.99999, in the order of the second group). There the column
  is a lower bound for `H(β)/log β` (their Proposition 3.5), stated as a bound on the Hausdorff dimension;
  the `L²` test does not appear in it. Their `λ` is the largest eigenvalue of `(1 − p)M₀ + pM₁` (§3) at
  `p = 1/2`, which puts the weights 1/4, 1/2, 1/4 on the edges `x → βx − 1`, `βx`, `βx + 1` of their graph:
  one quarter of the step weights of section "The proofs", on their finite vertex set `V_β` (described there). So `λ = r/4` when
  `r`, the growth rate of `Zₙ(f)`, is the largest eigenvalue of those weights on `V_β`, and the entry is
  `(log 4 − log r)/log β`: an entry above 1
  is `r < 4/β` and an entry below 1 is `r > 4/β`. An exact computation made in preparing this entry (not in
  the repository) reproduced all five printed decimals in all eleven rows under this reading; the reading
  itself is not formalized here.
* The clause for `X⁴ − X − 1` is proved in Theorem 1 (Section 3, "The α = 2 test cannot fire at λ = 1/Q") of the author's unpublished draft *Bernoulli
  convolutions at the Pisot gateway of xⁿ = x + 1* (17 July 2026), at the positive real root `Q` of
  `X⁴ − X − 1`. There an explicit strictly positive integer vector `v` (the draft's "Collatz–Wielandt witness", abstract) and rationals `θ < μ` with
  `θ·v ≤ Aᵀv ≤ μ·v` entrywise, verified in exact integer arithmetic, give `Zₙ ≤ μⁿ` for `n ≥ 1` and place
  the growth rate `lim Zₙ^(1/n)` in `[θ, μ]`; an exact rational comparison gives `μ < 4/Q` with margin at
  least 0.378712, so that `Zₙ < (4/Q)ⁿ` for every `n ≥ 1`; and the theorem concludes that "the Feng–Wang
  `α = 2` criterion can never fire at `λ = 1/Q`". The constant `μ = p/q` of
  `CoincidenceCount/Rows/RowQData.lean` is that draft's, the 1253 live states come from its graph builder,
  and its witness is checked by the kernel in this repository (section "Also proved in the repository, not
  compared"). The draft also records, from its lower witness (`θ > 4/M`, margin at least 9.80848438×10⁻⁶,
  `M` the positive root of `X⁴ − X³ − 1`; its Section 4) and its Section 5 (an exact anti-isomorphism between the two
  1253-state graphs, hence the same `Zₙ` for `X⁴ − X − 1` and `X⁴ − X³ − 1`), that "the `α=2` test does fire
  asymptotically for the sister" (Section 7): the clause for `X⁴ − X³ − 1`, for every large `n`. The
  repository proves that clause by its own certificate. The draft's Section 7 also gives, for `X³ − X − 1`, the
  certified growth rate `3.0195190526494805…` (±2×10⁻⁷⁰), which gives the correlation dimension
  `0.99999012…`; that is below 1, so the rate is above `4/β`: that row's clause for every large `n`. The draft is not public.
* What this repository adds: the statement about `Zₙ(f)` itself, from its definition, in exact arithmetic,
  checked by the Lean kernel: for every `n ≥ 1` in the five rows (for `X⁴ − X − 1`, a kernel check of the
  conclusion `Zₙ(f) < (4/β)ⁿ` of the draft's Theorem 1, and of the two facts behind the draft's reduction of
  `Zₙ(f)` to walks on the 1253 states (its Section 2: transfer recursion, Lemma 1, computer enumeration):
  `Zₙ(f)` is the weighted count of walks from `0` back to `0` in the full graph, and a walk from `0` that
  leaves the 1253 states never returns to `0`, inside the proof of `cert_boundT`; the bound itself is proved on
  the full graph), and for
  some `n ≥ 1` in the six (explicit values
  are proved in the library). It holds in every linearly ordered field, and the positive root is proved unique.
* Apart from the author's draft (above: the rows `X⁴ − X − 1`, `X⁴ − X³ − 1` and `X³ − X − 1`), whether the eleven
  comparisons have been stated in this form before is unknown. None was found in a thin
  search on 2026-12-01 (four web searches and the texts of Akiyama, Feng, Kempton and
  Persson and of Feng and Wang). That is a search result.
* On the Pisot side, `(4/β)ⁿ < Zₙ(f)` for every large `n` follows from a published theorem by an elementary
  step: Garsia (1963), Theorem 1.2 (the context paragraph under "Where the comparison comes from").

## The proofs

`Zₙ(f)` is first rewritten, by algebra alone, as a weighted count of walks of length `n` from the state
`0` back to `0` in a graph on `ℤᵐ` (`m = deg f`): a state is a remainder modulo `f`, a step is
`s ↦ X·s + e` with `e ∈ {0, 1, −1}`, with weight 2 for `e = 0` and weight 1 for `e = ±1`
(`CoincidenceCount/Count.lean`, `CoincidenceCount/Gen/Count.lean`, `CoincidenceCount/Gen/Fires.lean`;
an equality for every monic quartic, and for degrees 2 and 3 the inequality walks ≤ `Zₙ(f)`, the direction
the lower bounds use). For `f` the minimal polynomial of `β`, the graph `G` of Akiyama, Feng, Kempton and
Persson (2020, §3: an edge `x → βx + ε` for `ε ∈ {−1, 0, 1}`) is the part of this graph on their set `V_β`
(§2: the states reached from `0` with `|x⁽ʲ⁾| ≤ 1/(|β⁽ʲ⁾| − 1)` at every conjugate `β⁽ʲ⁾`, `β` included, of
modulus above 1), and there the weights are four times their matrix `(1 − p)M₀ + pM₁` at `p = 1/2`. The live states of the first group below and the listed
states of the second are exactly the states on a closed walk through `0` (checked by a computation outside the repository); see their pruned graph `G′` (§3.3) and the column "size of G′" of their
Table 1, which has the same sizes in ten rows and prints 1693 for `X⁴ − X − 1` (the author's draft,
Section 6, derives both 1693 and 1253 from one construction).

First group (upper bounds). For each `f` the repository carries a finite certificate: a list of "live"
states with positive integer weights `u`, a rational `μ = p/q` with `q·(2u(s₀) + u(s₁) + u(s₋₁)) ≤ p·u(s)` at
every live state, and a finite "trap" of states that can never return to `0`. That a state never returns
is proved from the roots of `f` outside the unit circle, in two real-arithmetic lemmas (one for a real root,
one for a complex pair, stated over `ℝ` through a quadratic factor) and integer interval checks, by the
argument in the proof of Lemma 2.3 of Akiyama, Feng, Kempton and Persson, stated as Lemma 1 of the author's
draft: once `|x⁽ʲ⁾| > 1/(|β⁽ʲ⁾| − 1)` at a conjugate `β⁽ʲ⁾` of modulus above 1, every step keeps it so.
This gives `qⁿ·Zₙ(f) ≤ pⁿ` for every `n`; a sign test at `4q/p` gives `p/q < 4/β`. Sizes: 21, 9, 25, 1253 and
21 live states, in the order of the first group.

Second group (lower bounds). For each `f`: a list of states with weights `u` and a rational `θ` with
`θ·u(s) ≤ 2u(s₀) + u(s₁) + u(s₋₁)`, and for each state a depth within which `0` is reached. This gives
`θⁿ ≤ Z_{D+n}(f)` for every `n`, with `D` the largest depth (`theta_pow_le` in each row module); a rational
bracket of `β` then gives one explicit `n` with `(4/β)ⁿ < Zₙ(f)`. Sizes: 5, 7, 9, 49, 179 and 1253 states, in the order of the second group.

Every finite check is a kernel evaluation (`decide` or `decide +kernel`); there is no `native_decide`. The certificates
were produced by scripts from the author's coincidence-graph builder, outside this repository; the scripts are not trusted, and the kernel re-checks
everything that is used. The positive root is shown unique by an algebraic identity in each row.

Controls (`CoincidenceCount/Controls.lean`, not compared): each of the eleven clauses, moved to the other
group, is false at the positive real root (`eleven_rows_flipped_false`); with 2 in place of 4 the bound for
`X⁴ − X − 1` fails at `n = 1` (`four_cannot_be_two`); for that row neither `1 ≤ n` nor `0 < β` can be
dropped (`one_le_n_needed`, `pos_needed`); and for `X² − X − 1` the inequality of the second group fails at
`n = 1` (`not_every_n_fires`). The row modules also derive the first values of `Zₙ(f)` from the
definition alone, with no graph (`Zn_small`).

## Also proved in the repository, not compared

None of the theorems of this section is compared, and `eleven_rows` does not use them. The complete list
of the theorems of these modules, with their axioms, is at the end of `Axioms.lean`.

The row `X⁴ − X − 1`: the witness of the certificate of Theorem 1 of the author's draft
(`CoincidenceCount/Rows/RowQWitness.lean`,
`CoincidenceCount/Rows/RowQLower.lean`; data in `RowQWitnessData.lean` and `RowQDepthData.lean`). The
author's certificate for this row is a positive integer vector `v` on the 1253 states and two rationals
`θ < μ` with `θ·v ≤ Aᵀv ≤ μ·v` entrywise, where `A` is the matrix of the step weights. The vector, `θ`
and `μ` are carried unchanged.

* `CoincidenceCount.RowQ.author_witness_ok` — one kernel evaluation: the vector has exactly the 1253 live
  states, `v(0) > 0`, and both inequalities hold at every state.
* `CoincidenceCount.RowQ.Zn_le_by_author_witness` — `qⁿ·Zₙ(f) ≤ pⁿ` for every `n`, with `μ = p/q`, from
  the upper inequality of that vector (the trap and the root tests are those of `row_ok`).
* `CoincidenceCount.RowQ.Zn_lt_by_author_witness` — the clause of this row, `Zₙ(f) < (4/β)ⁿ` for every
  positive root `β` of `f` in any linearly ordered field and every `n ≥ 1`, obtained through that bound
  and the sign test at `4q/p` of `row_ok`.
* `CoincidenceCount.RowQ.mu_margin` (in `CoincidenceCount/Rows/RowQ.lean`) — `μ + 0.378712 < 4/β` for every
  positive root `β` of `f` in any linearly ordered field.
* `CoincidenceCount.RowQ.author_sandwich` — `θⁿ·v(0) ≤ ∑ᵢ v(i)·Wₙ(i) ≤ μⁿ·v(0)` for every `n`, where
  `Wₙ(i)` is the weighted number of walks of length `n` from the state `i` to `0`.
* `CoincidenceCount.RowQ.reach_ok` — one kernel evaluation: each of the 1253 states is reached from `0` in
  at most 22 steps.
* `CoincidenceCount.RowQ.Zn_lower_explicit` — `θⁿ ≤ 1253·Zₙ₊₂₂(f)` for every `n`, written in `ℕ`.
* `CoincidenceCount.RowQ.theta_pow_le` — the same inequality in any linearly ordered field.
* `CoincidenceCount.RowQ.Zn_le_mu_pow` — `Zₙ(f) ≤ μⁿ` for every `n`, in any linearly ordered field.
* `CoincidenceCount.RowQ.width_lt` — `0 < μ − θ < 10⁻¹⁷²`.

These are finite inequalities for every `n`. No limit of `Zₙ(f)^(1/n)` is defined or bounded in the
repository.

The six rows of the second group at smaller explicit `n` (`CoincidenceCount/Gen/Levels.lean`,
`CoincidenceCount/Rows/Pisot1Sharp.lean` to `Pisot6Sharp.lean` with `Pisot6SharpData.lean`,
`CoincidenceCount/Rows/FiveSharp.lean`, `CoincidenceCount/Rows/SixSharp.lean`). Each statement is for every
positive root `β` of `f` in any linearly ordered field.

* `CoincidenceCount.Pisot1.fires_at_sharp` — for `X² − X − 1`, `(4/β)ⁿ < Zₙ(f)` at `n = 125`.
* `CoincidenceCount.Pisot2.fires_at_sharp` — for `X³ − X² − X − 1`, `(4/β)ⁿ < Zₙ(f)` at `n = 15`.
* `CoincidenceCount.Pisot3.fires_at_sharp` — for `X⁴ − X³ − X² − X − 1`, `(4/β)ⁿ < Zₙ(f)` at `n = 13`.
* `CoincidenceCount.Pisot4.fires_at_sharp` — for `X³ − X² − 1`, `(4/β)ⁿ < Zₙ(f)` at `n = 3541`.
* `CoincidenceCount.Pisot5.fires_at_sharp` — for `X³ − X − 1`, `(4/β)ⁿ < Zₙ(f)` at `n = 640049`.
* `CoincidenceCount.Pisot6.fires_at_sharp` — for `X⁴ − X³ − 1`, `(4/β)ⁿ < Zₙ(f)` at `n = 708944`.
* `CoincidenceCount.five_fire_at_sharp` — the first five statements together;
  `CoincidenceCount.six_fire_at_sharp` — all six.

Each of these `n` is an upper bound for the least `n` of its clause, and none is claimed least. The proofs
start the lower bound from kernel-checked lower bounds of the walk counts at a fixed length (level trees),
where the row modules start from one walk per state.

## Prior formalizations

None found. The pinned Mathlib has no file containing "Bernoulli convolution" and none containing the word
"Pisot" (text search, 2026-12-01). The registry's public data, queried on 2026-12-01 for `bernoulli`,
`pisot`, `coincidence`, `convolution`, `self-similar` and `beta-expansion`, returned no entry on Bernoulli
convolutions or on this count (titles and abstracts of the results returned).

## Relation to the author's other entries

The author's registered entry PALOMAR-2026-09-01-000012 (`stalex444/golden-family-boundary`) proves in the kernel what the table's
label says on three of the eleven rows. `FamilyBoundary.Q_not_pisot`: for the root `q > 1` of `q⁴ = q + 1`,
some other complex root has modulus above 1 (the row `X⁴ − X − 1`, "not Pisot").
`FamilyBoundary.psi_pisot_not_morphic` and `FamilyBoundary.b3_pisot_not_morphic`: for `ψ⁴ = ψ³ + 1` and for
`b³ = b² + 1`, every other complex root has modulus below 1 (the rows `X⁴ − X³ − 1` and `X³ − X² − 1`,
"Pisot"). None of these is used here.
The author's registered entry PALOMAR-2026-11-28-000094 (`Stalex444/arithmetic-of-time-inverse-tick-pisot`)
proves `InverseTickPisot.forward_pisot_iff`: for `n ≥ 2`, `Xⁿ − X − 1` has a root outside the unit circle
with every other root strictly inside exactly when `n = 2` or `n = 3`. So it gives the table's label on the
rows `X² − X − 1` and `X³ − X − 1` ("Pisot") and `X⁴ − X − 1` ("not Pisot"). It is not used here.

## Layout

* `Challenge.lean` — the definition and the compared statement; imports Mathlib only.
* `Solution.lean` — the same statement, proved by one `exact`; generated by `scripts/make_solution.py`.
* `comparator.json` — the Comparator configuration (one theorem).
* `CoincidenceCount/Defs.lean` — the definition (the block `Challenge.lean` carries).
* `CoincidenceCount/` — the proofs: the row `X⁴ − X³ + X² − X − 1` (`WalkBound`, `Nine`, `Audit`, `ZnDef`,
  `Count`, `Dead`, `Assembly`, `ZnSmall`), the general layer (`Gen/`), the other ten rows (`Rows/`;
  `Rows/Eleven.lean` assembles all eleven), `Controls.lean`, and `AxiomsAll.lean`. Not compared and not
  used by `eleven_rows`: `Rows/RowQWitness.lean`, `Rows/RowQLower.lean` and their data (`RowQWitnessData`,
  `RowQDepthData`); `Gen/Levels.lean`, `Rows/Pisot1Sharp.lean` to `Rows/Pisot6Sharp.lean`,
  `Rows/Pisot6SharpData.lean`, `Rows/FiveSharp.lean` and `Rows/SixSharp.lean`. `Rows/RowQCheck.lean`
  imports `FiveSharp`, `RowQWitnessData` and `RowQDepthData` for build order only. So these three files,
  `Gen/Levels.lean` and `Pisot1Sharp` to `Pisot5Sharp` are in the import closure of `Solution.lean`.
  `Rows/RowQWitness.lean`, `Rows/RowQLower.lean`, `Rows/Pisot6SharpData.lean`, `Rows/Pisot6Sharp.lean` and
  `Rows/SixSharp.lean` are not; `Pisot6SharpData` imports `RowQCheck` for build order only.
* `Axioms.lean`, `DefinitionAudit.lean`, `MATHLIB_DEFINITIONS.md` — the axiom listing, the audit of the
  definition, and the quoted Mathlib definitions.
* `BUILD.txt`, `SHA256SUMS` — the build record and the file hashes.

## Build

Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`lean-toolchain`,
`lake-manifest.json`).

```
lake exe cache get
lake build
lake build Axioms
```

`lake build` builds the library, `Challenge`, `Solution` and `DefinitionAudit`. The warnings are the
placeholder of `Challenge.lean` and linter warnings in the proof modules. The compared statement depends on
the axioms `propext`, `Classical.choice`, `Quot.sound` only. `BUILD.txt` records the build, the axioms and
a local run of the registry's Comparator.

Resources. One step is heavy in memory: the kernel evaluation of the `X⁴ − X − 1` certificate (1253 live states,
4868 trap states) in `CoincidenceCount/Rows/RowQCheck.lean`. Compiling that module took about 13.3 GiB
(14.3 GB) of memory in one process and one and a half minutes. The Comparator evaluates the certificate
twice more: its NanoDa replay took about 15.7 GiB and its Lean kernel replay about 12.7 GiB. These were
measured on macOS (Apple silicon, 24 GB); no Linux run was made. The memory figures are the highest
readings among the runs recorded in `BUILD.txt`, and the time is the shortest. The three recorded compiles
of the module took 94 s, 137 s and 226 s; the longest was made while the machine was paging. The module
imports the other row modules and, for build order only, `FiveSharp`, `RowQWitnessData` and
`RowQDepthData`, so that it is compiled after them and alone. The longest compile is that of
`CoincidenceCount/Rows/Pisot6Sharp.lean` (the levels for `n = 708944`): 414 s, in a run that peaked at
5.5 GiB (5.9 GB). It is compiled after `RowQCheck`, through the build-order import of
`Pisot6SharpData`, and `Solution.lean` does not import it. `BUILD.txt` gives the measured figures.

## Authorship, production and licence

Author: Stephanie Alexander (ORCID [0009-0003-7727-2565](https://orcid.org/0009-0003-7727-2565)).
The Lean was developed with AI assistance (Anthropic Claude, in Claude Code) under the author's direction.
The README, the notes of `Challenge.lean` and `formalization.yaml` were checked by separate AI review
sessions; the builds, the checks of `BUILD.txt` and a local run of the registry's Comparator were made on
the author's machine. `formalization.yaml` (`automation`, `review`) gives the account.

Licence: MIT (`LICENSE`). `MATHLIB_DEFINITIONS.md` quotes Mathlib (Apache 2.0), with attribution.

## References

* S. Akiyama, D.-J. Feng, T. Kempton, T. Persson, *On the Hausdorff dimension of Bernoulli convolutions*,
  Int. Math. Res. Not. IMRN 2020, no. 19, 6569–6595; doi:10.1093/imrn/rny209; arXiv:1801.07118.
* S. Alexander, *Bernoulli convolutions at the Pisot gateway of xⁿ = x + 1*, unpublished draft, 17 July 2026.
* D.-J. Feng, Y. Wang, *Bernoulli convolutions associated with certain non-Pisot numbers*, Adv. Math. 187
  (2004), no. 1, 173–194; doi:10.1016/j.aim.2003.05.002.
* A. M. Garsia, *Entropy and singularity of infinite convolutions*, Pacific J. Math. 13 (1963), no. 4,
  1159–1169; doi:10.2140/pjm.1963.13.1159.
