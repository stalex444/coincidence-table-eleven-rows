module
public import CoincidenceCount.Rows.Pisot1Sharp
public import CoincidenceCount.Rows.Pisot2Sharp
public import CoincidenceCount.Rows.Pisot3Sharp
public import CoincidenceCount.Rows.Pisot4Sharp
public import CoincidenceCount.Rows.Pisot5Sharp

@[expose] public section
/-!
# CoincidenceCount.Rows.FiveSharp

FIVE ROWS OF THE SECOND GROUP AT SMALLER EXPLICIT `n` (level trees: CoincidenceCount/Gen/Levels.lean and
CoincidenceCount/Rows/Pisot1Sharp.lean … Pisot5Sharp.lean): 125, 15, 13, 3541, 640049, against 497, 110, 171,
20816, 624422559675 in `six_fire_at` (CoincidenceCount/Rows/Eleven.lean).  Each is an upper bound of the
least `n`; none is proved to be the least.  The sixth row, `X⁴ − X³ − 1`, has no clause here: its smaller
explicit `n`, 708944, is in CoincidenceCount/Rows/Pisot6Sharp.lean, and the six together are `six_fire_at_sharp`
(CoincidenceCount/Rows/SixSharp.lean).
Nothing here is compared, and `eleven_rows` does not use this file.
-/

open Polynomial

namespace CoincidenceCount

/-- Five rows of the second group at smaller explicit `n` (each an upper bound of the least `n`; none is
claimed least). -/
theorem five_fire_at_sharp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ β : K, 0 < β → β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 125 < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) 125 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 15 < ((ZnOf (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 15 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 13 < ((ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 13 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β ^ 2 - 1 = 0 →
        (4 / β) ^ 3541 < ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 3541 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β - 1 = 0 →
        (4 / β) ^ 640049 < ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) 640049 : ℕ) : K)) :=
  ⟨fun β hβ hroot => Pisot1.fires_at_sharp β hβ hroot,
   fun β hβ hroot => Pisot2.fires_at_sharp β hβ hroot,
   fun β hβ hroot => Pisot3.fires_at_sharp β hβ hroot,
   fun β hβ hroot => Pisot4.fires_at_sharp β hβ hroot,
   fun β hβ hroot => Pisot5.fires_at_sharp β hβ hroot⟩

end CoincidenceCount
