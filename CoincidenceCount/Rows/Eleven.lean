module
public import CoincidenceCount.Assembly
public import CoincidenceCount.Rows.Unique
public import CoincidenceCount.Rows.RowQ
public import CoincidenceCount.Rows.Pisot1
public import CoincidenceCount.Rows.Pisot2
public import CoincidenceCount.Rows.Pisot3
public import CoincidenceCount.Rows.Pisot4
public import CoincidenceCount.Rows.Pisot5
public import CoincidenceCount.Rows.Pisot6

@[expose] public section
/-!
# CoincidenceCount.Rows.Eleven

THE ELEVEN ROWS UNDER ONE NAME.  `eleven_rows` is a conjunction of the eleven row theorems, nothing more:
  * the five polynomials that the table labels "not Pisot": for every positive root `β` and every `n ≥ 1`,
    `Zₙ(f) < (4/β)ⁿ` (the test never fires) — `CoincidenceCount.Zn_lt`, `Row1.Zn_lt`, `Row2.Zn_lt`, `Row3.Zn_lt`,
    `RowQ.Zn_lt`, unchanged;
  * the six that it labels "Pisot": for every positive root `β` there is `n ≥ 1` with `(4/β)ⁿ < Zₙ(f)` (the test
    fires) — `Pisot1.fires` … `Pisot6.fires`.
Every clause is for EVERY positive root of `f` in ANY linearly ordered field `K`; `eleven_pos_root_unique`
says that this names at most one number in each case (the only new proof in this file is the uniqueness
for the 9-state row `X⁴ − X³ + X² − X − 1`).
`six_fire_at`: the six clauses of the second kind at their explicit `n`.
The table is Table 1 of Akiyama, Feng, Kempton and Persson (2020). "Pisot" and "not Pisot" are its labels
and name the two groups (and the row modules `Pisot1` … `Pisot6`); no theorem here states that a
polynomial is or is not Pisot.
-/

open Polynomial

namespace CoincidenceCount

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A positive root of `X⁴ − X³ + X² − X − 1 = X(X − 1)(X² + 1) − 1` is larger than `1`. -/
theorem Row9.root_gt_one (x : K) (hx : 0 < x) (h : x ^ 4 - x ^ 3 + x ^ 2 - x - 1 = 0) : 1 < x := by
  by_contra hcon
  have hle : x ≤ 1 := not_lt.mp hcon
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.le (sub_nonneg.2 hle)
  have h2 : 0 ≤ x * (1 - x) * (x ^ 2 + 1) := mul_nonneg h1 (by positivity)
  have e : x * (1 - x) * (x ^ 2 + 1) = -(x ^ 4 - x ^ 3 + x ^ 2 - x) := by ring
  linarith

/-- The 9-state row: the positive root of `X⁴ − X³ + X² − X − 1` is unique, in any linearly ordered field. -/
theorem Row9.pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 4 - x ^ 3 + x ^ 2 - x - 1 = 0) (fy : y ^ 4 - y ^ 3 + y ^ 2 - y - 1 = 0) : x = y := by
  have hx1 := Row9.root_gt_one x hx fx
  have hy1 := Row9.root_gt_one y hy fy
  have t1 : 0 < y ^ 2 * (y - 1) := mul_pos (by positivity) (by linarith)
  have t2 : 0 < x ^ 2 * (x - 1) := mul_pos (by positivity) (by linarith)
  have t3 : 0 < y * x * (x + y - 1) := mul_pos (mul_pos hy hx) (by linarith)
  have hQ : 0 < y ^ 2 * (y - 1) + x ^ 2 * (x - 1) + y * x * (x + y - 1) + (x + y - 1) := by linarith
  have key : (y - x) * (y ^ 2 * (y - 1) + x ^ 2 * (x - 1) + y * x * (x + y - 1) + (x + y - 1)) = 0 := by
    linear_combination fy - fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

end

/-- THE ELEVEN ROWS.  For every linearly ordered field `K`:
for each of the five polynomials that the table labels "not Pisot", every positive root `β` and every `n ≥ 1`
satisfy `Zₙ(f) < (4/β)ⁿ`; for each of the six that it labels "Pisot", every positive root `β` has some `n ≥ 1`
with `(4/β)ⁿ < Zₙ(f)`.  A conjunction of the eleven row theorems. -/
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
        ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 4 - X ^ 3 - 1 : ℤ[X]) n : ℕ) : K)) :=
  ⟨fun β hβ hroot n hn => Row1.Zn_lt β hβ hroot n hn,
   fun β hβ hroot n hn => Zn_lt β hβ hroot n hn,
   fun β hβ hroot n hn => Row3.Zn_lt β hβ hroot n hn,
   fun β hβ hroot n hn => RowQ.Zn_lt β hβ hroot n hn,
   fun β hβ hroot n hn => Row2.Zn_lt β hβ hroot n hn,
   fun β hβ hroot => Pisot1.fires β hβ hroot,
   fun β hβ hroot => Pisot2.fires β hβ hroot,
   fun β hβ hroot => Pisot3.fires β hβ hroot,
   fun β hβ hroot => Pisot4.fires β hβ hroot,
   fun β hβ hroot => Pisot5.fires β hβ hroot,
   fun β hβ hroot => Pisot6.fires β hβ hroot⟩

/-- In each of the eleven rows the hypotheses "`β > 0`, `f(β) = 0`" name at most one element of `K`. -/
theorem eleven_pos_root_unique {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (hx : 0 < x) (hy : 0 < y) :
    (x ^ 4 - x ^ 3 - x ^ 2 + x - 1 = 0 → y ^ 4 - y ^ 3 - y ^ 2 + y - 1 = 0 → x = y)
    ∧ (x ^ 4 - x ^ 3 + x ^ 2 - x - 1 = 0 → y ^ 4 - y ^ 3 + y ^ 2 - y - 1 = 0 → x = y)
    ∧ (x ^ 4 - x ^ 2 - 1 = 0 → y ^ 4 - y ^ 2 - 1 = 0 → x = y)
    ∧ (x ^ 4 - x - 1 = 0 → y ^ 4 - y - 1 = 0 → x = y)
    ∧ (x ^ 4 + x ^ 3 - x ^ 2 - x - 1 = 0 → y ^ 4 + y ^ 3 - y ^ 2 - y - 1 = 0 → x = y)
    ∧ (x ^ 2 - x - 1 = 0 → y ^ 2 - y - 1 = 0 → x = y)
    ∧ (x ^ 3 - x ^ 2 - x - 1 = 0 → y ^ 3 - y ^ 2 - y - 1 = 0 → x = y)
    ∧ (x ^ 4 - x ^ 3 - x ^ 2 - x - 1 = 0 → y ^ 4 - y ^ 3 - y ^ 2 - y - 1 = 0 → x = y)
    ∧ (x ^ 3 - x ^ 2 - 1 = 0 → y ^ 3 - y ^ 2 - 1 = 0 → x = y)
    ∧ (x ^ 3 - x - 1 = 0 → y ^ 3 - y - 1 = 0 → x = y)
    ∧ (x ^ 4 - x ^ 3 - 1 = 0 → y ^ 4 - y ^ 3 - 1 = 0 → x = y) :=
  ⟨Row1.pos_root_unique x y hx hy, Row9.pos_root_unique x y hx hy, Row3.pos_root_unique x y hx hy,
   RowQ.pos_root_unique x y hx hy, Row2.pos_root_unique x y hx hy,
   Pisot1.pos_root_unique x y hx hy, Pisot2.pos_root_unique x y hx hy,
   Pisot3.pos_root_unique x y hx hy, Pisot4.pos_root_unique x y hx hy,
   Pisot5.pos_root_unique x y hx hy, Pisot6.pos_root_unique x y hx hy⟩

/-- The six rows of the second group at explicit `n` (each an upper bound of the least `n`; none is claimed
least). -/
theorem six_fire_at {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ β : K, 0 < β → β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 497 < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) 497 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 110 < ((ZnOf (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 110 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 171 < ((ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 171 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β ^ 2 - 1 = 0 →
        (4 / β) ^ 20816 < ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 20816 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β - 1 = 0 →
        (4 / β) ^ 624422559675 < ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) 624422559675 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 3 - 1 = 0 →
        (4 / β) ^ 4330747877588887 < ((ZnOf (X ^ 4 - X ^ 3 - 1 : ℤ[X]) 4330747877588887 : ℕ) : K)) :=
  ⟨fun β hβ hroot => Pisot1.fires_at β hβ hroot, fun β hβ hroot => Pisot2.fires_at β hβ hroot,
   fun β hβ hroot => Pisot3.fires_at β hβ hroot, fun β hβ hroot => Pisot4.fires_at β hβ hroot,
   fun β hβ hroot => Pisot5.fires_at β hβ hroot, fun β hβ hroot => Pisot6.fires_at β hβ hroot⟩

end CoincidenceCount
