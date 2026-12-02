module
public import Mathlib
public import CoincidenceCount.Rows.Eleven

@[expose] public section
/-!
# Solution

The statement of `Challenge.lean`, stated identically, proved by one `exact` of the library theorem
`CoincidenceCount.eleven_rows` (CoincidenceCount/Rows/Eleven.lean). The definition `CoincidenceCount.ZnOf`
is that of the imported module `CoincidenceCount.Defs`, whose text `Challenge.lean` carries.
This file is generated from `Challenge.lean` by `scripts/make_solution.py`.
-/

set_option autoImplicit false

open Polynomial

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
  exact CoincidenceCount.eleven_rows

end CoincidenceTable
