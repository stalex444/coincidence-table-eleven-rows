module
public import CoincidenceCount.Rows.Eleven
public import CoincidenceCount.Rows.RowQControls

@[expose] public section
/-!
# CoincidenceCount.Controls

Controls on the compared statement `eleven_rows`. Nothing here is compared, and nothing here is used by
the proof of `eleven_rows`.

* `eleven_pos_real_root_exists` — the hypotheses are satisfiable: each of the eleven polynomials has a
  positive real root (so no clause of `eleven_rows` is empty at `K = ℝ`).
* `eleven_rows_flipped_false` — every row flipped is false: at a positive real root of each polynomial of
  the first group the "for some `n`" form fails, and at a positive real root of each polynomial of the
  second group the "for every `n`" form fails. So the two forms are not interchangeable, and
  `eleven_rows` could not be proved with any row moved to the other group.
* `four_cannot_be_two` — the constant `4` matters: for `X⁴ − X − 1` the bound `Zₙ(f) < (c/β)ⁿ` with `c = 2`
  in place of `4` fails at `n = 1` (`Z₁ = 2 ≥ 2/β`, since `β > 1`).
* `one_le_n_needed`, `pos_needed` — for `X⁴ − X − 1`, neither `1 ≤ n` nor `0 < β` can be dropped
  (restated from `CoincidenceCount/Rows/RowQControls.lean`).
* `not_every_n_fires` — in the second group "for some `n`" cannot be "for every `n ≥ 1`": for
  `X² − X − 1` the inequality `(4/β)ⁿ < Zₙ(f)` fails at `n = 1`.
-/

open Polynomial

namespace CoincidenceCount

/-- Non-vacuity: each of the eleven polynomials has a positive real root. -/
theorem eleven_pos_real_root_exists :
    (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 2 - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 + β ^ 3 - β ^ 2 - β - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 2 - β - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 3 - β ^ 2 - β - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 3 - β ^ 2 - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 3 - β - 1 = 0)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 3 - 1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨β, h1, -, h3⟩ := Row1.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := exists_rootR
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := Row3.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := RowQ.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := Row2.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := Pisot1.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := Pisot2.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := Pisot3.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := Pisot4.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := Pisot5.exists_pos_root
    exact ⟨β, by linarith, h3⟩
  · obtain ⟨β, h1, -, h3⟩ := Pisot6.exists_pos_root
    exact ⟨β, by linarith, h3⟩

/-- CONTROL, every row flipped. For each polynomial of the first group there is a positive real root at
which the "for some `n`" form is false; for each polynomial of the second group there is a positive real
root at which the "for every `n ≥ 1`" form is false. -/
theorem eleven_rows_flipped_false :
    (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 3 - β ^ 2 + β - 1 = 0 ∧
        ¬ ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 4 - X ^ 3 - X ^ 2 + X - 1 : ℤ[X]) n : ℕ) : ℝ))
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 3 + β ^ 2 - β - 1 = 0 ∧
        ¬ ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 4 - X ^ 3 + X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : ℝ))
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 2 - 1 = 0 ∧
        ¬ ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 4 - X ^ 2 - 1 : ℤ[X]) n : ℕ) : ℝ))
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β - 1 = 0 ∧
        ¬ ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) n : ℕ) : ℝ))
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 + β ^ 3 - β ^ 2 - β - 1 = 0 ∧
        ¬ ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 4 + X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : ℝ))
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 2 - β - 1 = 0 ∧
        ¬ ∀ n : ℕ, 1 ≤ n → ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : ℝ) < (4 / β) ^ n)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 3 - β ^ 2 - β - 1 = 0 ∧
        ¬ ∀ n : ℕ, 1 ≤ n → ((ZnOf (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : ℝ) < (4 / β) ^ n)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0 ∧
        ¬ ∀ n : ℕ, 1 ≤ n → ((ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : ℝ) < (4 / β) ^ n)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 3 - β ^ 2 - 1 = 0 ∧
        ¬ ∀ n : ℕ, 1 ≤ n → ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) n : ℕ) : ℝ) < (4 / β) ^ n)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 3 - β - 1 = 0 ∧
        ¬ ∀ n : ℕ, 1 ≤ n → ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) n : ℕ) : ℝ) < (4 / β) ^ n)
    ∧ (∃ β : ℝ, 0 < β ∧ β ^ 4 - β ^ 3 - 1 = 0 ∧
        ¬ ∀ n : ℕ, 1 ≤ n → ((ZnOf (X ^ 4 - X ^ 3 - 1 : ℤ[X]) n : ℕ) : ℝ) < (4 / β) ^ n) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := eleven_rows (K := ℝ)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := eleven_pos_real_root_exists
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨β, hβ, h⟩ := e1
    exact ⟨β, hβ, h, fun ⟨n, hn, hlt⟩ => lt_asymm hlt (r1 β hβ h n hn)⟩
  · obtain ⟨β, hβ, h⟩ := e2
    exact ⟨β, hβ, h, fun ⟨n, hn, hlt⟩ => lt_asymm hlt (r2 β hβ h n hn)⟩
  · obtain ⟨β, hβ, h⟩ := e3
    exact ⟨β, hβ, h, fun ⟨n, hn, hlt⟩ => lt_asymm hlt (r3 β hβ h n hn)⟩
  · obtain ⟨β, hβ, h⟩ := e4
    exact ⟨β, hβ, h, fun ⟨n, hn, hlt⟩ => lt_asymm hlt (r4 β hβ h n hn)⟩
  · obtain ⟨β, hβ, h⟩ := e5
    exact ⟨β, hβ, h, fun ⟨n, hn, hlt⟩ => lt_asymm hlt (r5 β hβ h n hn)⟩
  · obtain ⟨β, hβ, h⟩ := e6
    refine ⟨β, hβ, h, fun hall => ?_⟩
    obtain ⟨n, hn, hlt⟩ := r6 β hβ h
    exact lt_asymm hlt (hall n hn)
  · obtain ⟨β, hβ, h⟩ := e7
    refine ⟨β, hβ, h, fun hall => ?_⟩
    obtain ⟨n, hn, hlt⟩ := r7 β hβ h
    exact lt_asymm hlt (hall n hn)
  · obtain ⟨β, hβ, h⟩ := e8
    refine ⟨β, hβ, h, fun hall => ?_⟩
    obtain ⟨n, hn, hlt⟩ := r8 β hβ h
    exact lt_asymm hlt (hall n hn)
  · obtain ⟨β, hβ, h⟩ := e9
    refine ⟨β, hβ, h, fun hall => ?_⟩
    obtain ⟨n, hn, hlt⟩ := r9 β hβ h
    exact lt_asymm hlt (hall n hn)
  · obtain ⟨β, hβ, h⟩ := e10
    refine ⟨β, hβ, h, fun hall => ?_⟩
    obtain ⟨n, hn, hlt⟩ := r10 β hβ h
    exact lt_asymm hlt (hall n hn)
  · obtain ⟨β, hβ, h⟩ := e11
    refine ⟨β, hβ, h, fun hall => ?_⟩
    obtain ⟨n, hn, hlt⟩ := r11 β hβ h
    exact lt_asymm hlt (hall n hn)

/-- CONTROL, the constant. For `f = X⁴ − X − 1`, with `2` in place of `4` the bound of the first group
fails at `n = 1`, at every positive root `β` in every linearly ordered field: `Z₁(f) = 2` and `2/β < 2`. -/
theorem four_cannot_be_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β - 1 = 0) :
    ¬ ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) 1 : ℕ) : K) < (2 / β) ^ 1 := by
  have h1 : 1 < β := RowQ.root_gt_one β hβ hroot
  have h2 : ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) 1 : ℕ) : K) = 2 := by
    rw [RowQ.Zn_small.1]
    norm_num
  rw [pow_one, h2, not_lt, div_le_iff₀ hβ]
  linarith

/-- CONTROL, `1 ≤ n` is needed: at `n = 0` the conclusion of the `X⁴ − X − 1` clause is false for every
`β`. -/
theorem one_le_n_needed {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (β : K) :
    ¬ (((ZnOf (X ^ 4 - X - 1 : ℤ[X]) 0 : ℕ) : K) < (4 / β) ^ 0) :=
  RowQ.not_lt_at_zero β

/-- CONTROL, `0 < β` is needed: `X⁴ − X − 1` has a real root at which the conclusion of its clause is
false at `n = 1` (the negative root). -/
theorem pos_needed : ∃ γ : ℝ, γ ^ 4 - γ - 1 = 0
    ∧ ¬ (((ZnOf (X ^ 4 - X - 1 : ℤ[X]) 1 : ℕ) : ℝ) < (4 / γ) ^ 1) :=
  RowQ.neg_root_fails

/-- CONTROL, "for some `n`" is not "for every `n ≥ 1`" in the second group: for `X² − X − 1` the
inequality `(4/β)ⁿ < Zₙ(f)` fails at `n = 1`. -/
theorem not_every_n_fires {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) :
    ¬ (4 / β) ^ 1 < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) 1 : ℕ) : K) :=
  Pisot1.not_at_one β hβ hroot

end CoincidenceCount
