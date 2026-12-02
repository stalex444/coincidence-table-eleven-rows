module
public import CoincidenceCount.Rows.FiveSharp
public import CoincidenceCount.Rows.Pisot6Sharp

@[expose] public section
/-!
# CoincidenceCount.Rows.SixSharp

THE SIX ROWS OF THE SECOND GROUP AT SMALLER EXPLICIT `n`: the five of `five_fire_at_sharp`
(CoincidenceCount/Rows/FiveSharp.lean) at 125, 15, 13, 3541 and 640049, and the sixth row, `X⁴ − X³ − 1`, at
708944 (`CoincidenceCount.Pisot6.fires_at_sharp`, CoincidenceCount/Rows/Pisot6Sharp.lean), against 497, 110,
171, 20816, 624422559675 and 4330747877588887 in `six_fire_at` (CoincidenceCount/Rows/Eleven.lean).  Each is an
upper bound of the least `n`; none is proved to be the least.
Nothing here is compared, and `eleven_rows` does not use this file.
-/

open Polynomial

namespace CoincidenceCount

/-- The six rows of the second group at smaller explicit `n` (each an upper bound of the least `n`; none is
claimed least). -/
theorem six_fire_at_sharp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ β : K, 0 < β → β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 125 < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) 125 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 15 < ((ZnOf (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 15 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0 →
        (4 / β) ^ 13 < ((ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 13 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β ^ 2 - 1 = 0 →
        (4 / β) ^ 3541 < ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 3541 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 3 - β - 1 = 0 →
        (4 / β) ^ 640049 < ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) 640049 : ℕ) : K))
    ∧ (∀ β : K, 0 < β → β ^ 4 - β ^ 3 - 1 = 0 →
        (4 / β) ^ 708944 < ((ZnOf (X ^ 4 - X ^ 3 - 1 : ℤ[X]) 708944 : ℕ) : K)) :=
  let h := five_fire_at_sharp (K := K)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
   fun β hβ hroot => Pisot6.fires_at_sharp β hβ hroot⟩

end CoincidenceCount
