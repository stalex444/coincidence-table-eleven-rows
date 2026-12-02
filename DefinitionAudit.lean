module
public import Mathlib

@[expose] public section
/-!
# Audit of the definition

The compared statement of `Challenge.lean` rests on one definition of this entry, `CoincidenceCount.ZnOf`,
and on Mathlib (pinned revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`): `Nat.card`, `Polynomial`
(`ℤ[X]`, `C`, `X`), divisibility `∣` in a commutative ring, `Fin`, sums over `Fin n`, and the classes `Field`,
`LinearOrder`, `IsStrictOrderedRing`. The pinned source text of the Mathlib definitions is quoted, with
permalinks, in `MATHLIB_DEFINITIONS.md`.

This file imports Mathlib only, is built with the package (a default target) and is not part of the
compared set. It carries the definition block of `Challenge.lean` with the same text and records, as
kernel-checked theorems, the facts about the definition that the informal account relies on:

* `finite_pairs` — the type of pairs being counted is finite, so `Nat.card` is its number of elements (and
  not the value `0` that `Nat.card` gives to an infinite type); `ZnOf_eq_fintype_card` says the same with
  `Fintype.card`.
* `two_pow_le_ZnOf`, `ZnOf_le_four_pow` — `2ⁿ ≤ Zₙ(f) ≤ 4ⁿ` for every `f`: the pairs `(i, i)` always count,
  and there are `4ⁿ` pairs in all.
* `ZnOf_zero` — `Z₀(f) = 1` (one pair of empty words; the empty sum is `0`). So the hypothesis `1 ≤ n` in
  the first five clauses of the compared statement excludes a case in which the conclusion `1 < 1` is false.
* `ZnOf_one_poly` — the degenerate polynomial `f = 1` divides everything: `Zₙ(1) = 4ⁿ`.
* `dvd_iff_aeval_eq_zero`, `ZnOf_minpoly` — the reading as coincidences. If `β` is an algebraic integer in a
  field `K` of characteristic zero and `f` is its minimal polynomial over `ℤ`, then `f ∣ P` exactly when
  `P(β) = 0`, and so `Zₙ(f)` is the number of pairs `(i, j)` of 0/1 words of length `n` with
  `∑ₖ iₖ βᵏ = ∑ₖ jₖ βᵏ`. This is a statement about `minpoly ℤ β`. That each of the eleven polynomials of the
  compared statement is the minimal polynomial of its positive root (that is, that it is irreducible) is
  NOT proved in this entry, and the compared statement does not need it: it is about divisibility by `f`.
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

namespace DefinitionAudit

open CoincidenceCount

/-- The type of pairs counted by `ZnOf f n` is finite. -/
theorem finite_pairs (f : ℤ[X]) (n : ℕ) :
    Finite {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} :=
  inferInstance

open Classical in
/-- `ZnOf f n` is the number of elements of that finite type. -/
theorem ZnOf_eq_fintype_card (f : ℤ[X]) (n : ℕ) :
    ZnOf f n = Fintype.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} :=
  Nat.card_eq_fintype_card

/-- There are `2ⁿ` words of length `n`. -/
theorem card_words (n : ℕ) : Nat.card (Fin n → Fin 2) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- `2ⁿ ≤ Zₙ(f)`: the pairs `(i, i)` always count. -/
theorem two_pow_le_ZnOf (f : ℤ[X]) (n : ℕ) : 2 ^ n ≤ ZnOf f n := by
  have hinj : Function.Injective (fun u : Fin n → Fin 2 =>
      (⟨(u, u), by simp⟩ : {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
        f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)})) := by
    intro u v h
    exact congrArg (fun w => w.1.1) h
  have h := Nat.card_le_card_of_injective _ hinj
  rw [card_words] at h
  exact h

/-- `Zₙ(f) ≤ 4ⁿ`: there are `4ⁿ` pairs of words in all. -/
theorem ZnOf_le_four_pow (f : ℤ[X]) (n : ℕ) : ZnOf f n ≤ 4 ^ n := by
  have h := Nat.card_le_card_of_injective
    (Subtype.val : {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} → _)
    Subtype.val_injective
  have h2 : Nat.card ((Fin n → Fin 2) × (Fin n → Fin 2)) = 4 ^ n := by
    rw [Nat.card_prod, card_words, ← mul_pow]
    norm_num
  rw [h2] at h
  exact h

/-- `Z₀(f) = 1`. -/
theorem ZnOf_zero (f : ℤ[X]) : ZnOf f 0 = 1 := by
  have h1 := two_pow_le_ZnOf f 0
  have h2 := ZnOf_le_four_pow f 0
  simp only [pow_zero] at h1 h2
  exact le_antisymm h2 h1

/-- The degenerate polynomial `1`: every pair counts, `Zₙ(1) = 4ⁿ`. -/
theorem ZnOf_one_poly (n : ℕ) : ZnOf (1 : ℤ[X]) n = 4 ^ n := by
  have h : ZnOf (1 : ℤ[X]) n = Nat.card ((Fin n → Fin 2) × (Fin n → Fin 2)) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun w => one_dvd _)
  rw [h, Nat.card_prod, card_words, ← mul_pow]
  norm_num

/-- For an algebraic integer `β` of a field of characteristic zero, the minimal polynomial of `β` over `ℤ`
divides `p ∈ ℤ[X]` exactly when `p(β) = 0` (Mathlib's `minpoly.isIntegrallyClosed_dvd_iff`, restated). -/
theorem dvd_iff_aeval_eq_zero {K : Type*} [Field K] [CharZero K] (β : K) (hβ : IsIntegral ℤ β)
    (p : ℤ[X]) : minpoly ℤ β ∣ p ↔ aeval β p = 0 :=
  (minpoly.isIntegrallyClosed_dvd_iff hβ p).symm

/-- The reading as coincidences: for the minimal polynomial `f` over `ℤ` of an algebraic integer `β` of a
field of characteristic zero, `Zₙ(f)` is the number of pairs `(i, j)` of 0/1 words of length `n` with
`∑ₖ iₖ βᵏ = ∑ₖ jₖ βᵏ`. -/
theorem ZnOf_minpoly {K : Type*} [Field K] [CharZero K] (β : K) (hβ : IsIntegral ℤ β) (n : ℕ) :
    ZnOf (minpoly ℤ β) n = Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      ∑ k : Fin n, ((w.1 k : ℕ) : K) * β ^ (k : ℕ) = ∑ k : Fin n, ((w.2 k : ℕ) : K) * β ^ (k : ℕ)} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w => ?_)
  have h : aeval β (∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ))
      = ∑ k : Fin n, ((w.1 k : ℕ) : K) * β ^ (k : ℕ) - ∑ k : Fin n, ((w.2 k : ℕ) : K) * β ^ (k : ℕ) := by
    simp [sub_mul, Finset.sum_sub_distrib]
  rw [dvd_iff_aeval_eq_zero β hβ, h, sub_eq_zero]

end DefinitionAudit

#print axioms DefinitionAudit.finite_pairs
#print axioms DefinitionAudit.ZnOf_eq_fintype_card
#print axioms DefinitionAudit.card_words
#print axioms DefinitionAudit.two_pow_le_ZnOf
#print axioms DefinitionAudit.ZnOf_le_four_pow
#print axioms DefinitionAudit.ZnOf_zero
#print axioms DefinitionAudit.ZnOf_one_poly
#print axioms DefinitionAudit.dvd_iff_aeval_eq_zero
#print axioms DefinitionAudit.ZnOf_minpoly
