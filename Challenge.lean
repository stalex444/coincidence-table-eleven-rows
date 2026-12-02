module
public import Mathlib

@[expose] public section
/-!
# The coincidence count against (4/β)ⁿ for the eleven polynomials of a published table

For `f ∈ ℤ[X]` and `n ∈ ℕ`, `Zₙ(f)` (`CoincidenceCount.ZnOf f n`, defined below) is the number of pairs
`(i, j)` of words of length `n` in the letters `0`, `1` such that `f` divides `∑ₖ (iₖ − jₖ) Xᵏ` in `ℤ[X]`.

This entry compares exactly one statement, `CoincidenceTable.eleven_rows`, a conjunction of eleven clauses:
one for each of the eleven polynomials of Table 1 of Akiyama, Feng, Kempton and Persson, "On the Hausdorff
dimension of Bernoulli convolutions" (IMRN 2020; arXiv:1801.07118), whose caption is "Lower bounds for all
hyperbolic β of degree 2, 3 and 4". Each clause is about every positive root `β` of `f` in an arbitrary
linearly ordered field `K`:

* for the five polynomials that the table labels "not Pisot" (`X⁴ − X³ − X² + X − 1`, `X⁴ − X³ + X² − X − 1`,
  `X⁴ − X² − 1`, `X⁴ − X − 1`, `X⁴ + X³ − X² − X − 1`): `Zₙ(f) < (4/β)ⁿ` for every `n ≥ 1`;
* for the six that it labels "Pisot" (`X² − X − 1`, `X³ − X² − X − 1`, `X⁴ − X³ − X² − X − 1`, `X³ − X² − 1`,
  `X³ − X − 1`, `X⁴ − X³ − 1`): `(4/β)ⁿ < Zₙ(f)` for some `n ≥ 1`.

Where the comparison comes from. For `0 < λ < 1`, Lemma 2.3(b) of Feng and Wang, "Bernoulli convolutions
associated with certain non-Pisot numbers" (Adv. Math. 187 (2004)), taken with `α = 2`, reads: if
`(2λ)ⁿ < 2⁻ⁿ ∑ₖ |A_{n,k}|²` for some `n ≥ 1`, then the density of the Bernoulli convolution `ν_λ`, if it exists,
is not in `L²`. For `λ = 1/β` and `f` the minimal polynomial of `β`, the sum is `Zₙ(f)` (reverse the words)
and the inequality is `(4/β)ⁿ < Zₙ(f)`.

What is not claimed, and not formalized.
(a) Nothing about a measure, a density or `L²`. Bernoulli convolutions are not defined here; Feng and Wang's
  lemma, and the equality of `Zₙ(f)` with their sum, are not formalized.
(b) The statement does not say which of the eleven polynomials are Pisot, nor that they are irreducible.
  The split into five and six follows the table's labels.
(c) No `n` in the six "for some `n`" clauses is claimed to be least.
(d) Novelty of the eleven comparisons. Each agrees with the table's printed column `−log λ / log β`
  (numerical, five decimals: above 1 in the five rows, below 1 in the six). What this entry adds is the
  statement about `Zₙ(f)` itself, from the definition, in exact arithmetic: for every `n ≥ 1` in the five
  rows and for some `n ≥ 1` in the six (README.md, "What is published").

Proved in the repository and not compared: in each clause "`0 < β`, `f(β) = 0`" names at most one element
of `K` (`CoincidenceCount.eleven_pos_root_unique`); such a `β` exists in `ℝ`
(`CoincidenceCount.eleven_pos_real_root_exists`); and each clause moved to the other group is false at that
real root (`CoincidenceCount.eleven_rows_flipped_false`).
-/

set_option autoImplicit false

open Polynomial

namespace CoincidenceCount

-- BEGIN DEFINITION
/-- `ZnOf f n`, written `Zₙ(f)`: the number of pairs `(i, j)` of words of length `n` in the letters `0`, `1`
such that `f` divides the difference polynomial `∑ₖ (iₖ − jₖ) Xᵏ` in `ℤ[X]` (`k = 0, …, n − 1`). The type of
pairs is finite, so `Nat.card` is its number of elements. `Zₙ(f) ≥ 2ⁿ` (the pairs with `i = j`) and
`Z₀(f) = 1`. -/
noncomputable def ZnOf (f : ℤ[X]) (n : ℕ) : ℕ :=
  Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
    f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)}
-- END DEFINITION

end CoincidenceCount

namespace CoincidenceTable

open CoincidenceCount

/-- **The eleven rows.** For every linearly ordered field `K`: for each of the five polynomials `f` of the
first group, every positive root `β` of `f` in `K` and every `n ≥ 1` satisfy `Zₙ(f) < (4/β)ⁿ`; for each of
the six polynomials of the second group, every positive root `β` of `f` in `K` has some `n ≥ 1` with
`(4/β)ⁿ < Zₙ(f)`. -/
theorem eleven_rows {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    -- first group: `Zₙ(f) < (4/β)ⁿ` for every `n ≥ 1`
    (∀ β : K, 0 < β → β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0 → ∀ n : ℕ, 1 ≤ n →
        ((ZnOf (X ^ 4 - X ^ 3 - X ^ 2 + X - 1 : ℤ[X]) n : ℕ) : K) < (4 / β) ^ n)
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0 → ∀ n : ℕ, 1 ≤ n →
        ((ZnOf (X ^ 4 - X ^ 3 + X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : K) < (4 / β) ^ n)
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 2 - 1 = 0 → ∀ n : ℕ, 1 ≤ n →
        ((ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) n : ℕ) : K) < (4 / β) ^ n)
    ∧ (∀ β : K, 0 < β → β ^ 4 - β - 1 = 0 → ∀ n : ℕ, 1 ≤ n →
        ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) n : ℕ) : K) < (4 / β) ^ n)
    ∧ (∀ β : K, 0 < β → β ^ 4 + β ^ 3 - β ^ 2 - β - 1 = 0 → ∀ n : ℕ, 1 ≤ n →
        ((ZnOf (X ^ 4 + X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : K) < (4 / β) ^ n)
    -- second group: `(4/β)ⁿ < Zₙ(f)` for some `n ≥ 1`
    ∧ (∀ β : K, 0 < β → β ^ 2 - β - 1 = 0 →
        ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β ^ 2 - β - 1 = 0 →
        ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0 →
        ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β ^ 2 - 1 = 0 →
        ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) n : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β - 1 = 0 →
        ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) n : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 3 - 1 = 0 →
        ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 4 - X ^ 3 - 1 : ℤ[X]) n : ℕ) : K)) := by
  sorry

end CoincidenceTable
