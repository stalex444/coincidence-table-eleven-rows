module
public import CoincidenceCount.Gen.Levels
public import CoincidenceCount.Rows.Pisot1

@[expose] public section
/-!
# CoincidenceCount.Rows.Pisot1Sharp

Generated (row 1) by a script that is not in this repository.  A SHARPER EXPLICIT `n` for f = X ^ 2 - X - 1, through level trees
(CoincidenceCount/Gen/Levels.lean), with the weight vector `ut`, `θ = thNum/thDen` and the bracket of `β` of
CoincidenceCount/Rows/Pisot1.lean, unchanged.  The script is not trusted: the kernel re-checks every level
(`lb0` … `lb20`), the base inequality (`base_ok`) and the power inequality (`hN_sharp`).

Level `k` (`lv k`) holds, for each trimmed state `s`, the number of weighted walks of length `k` from `s` to `0`
inside the trimmed graph (states with value 0 omitted): 21 levels, 99 nodes in all.  Each level is
checked against the one below by its own small theorem.  Then `G·u(s) ≤ H·lv20(s)` at every state gives
`θⁿ·G·u(0) ≤ H·Z_(20+n)(f)`, and the test fires at `n = 20 + 105 = 125`.
`fires_at_sharp` is an upper bound of the least `n`; that it is the least is NOT proved.
-/

open Polynomial

namespace CoincidenceCount.Pisot1

section Data
local notation "L" => STree.leaf
local notation "N" => STree.node

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 0: 1 states. -/
def lv0 : STree :=
  (N L (0, 0, 0, 0) 1 L)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 1: 3 states. -/
def lv1 : STree :=
  (N (N L (-1, 1, 0, 0) 1 L) (0, 0, 0, 0) 2 (N L (1, -1, 0, 0) 1 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 2: 5 states. -/
def lv2 : STree :=
  (N (N (N L (-1, 0, 0, 0) 1 L) (-1, 1, 0, 0) 2 L) (0, 0, 0, 0) 4 (N (N L (1, -1, 0, 0) 2 L) (1, 0, 0, 0) 1
  L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 3: 5 states. -/
def lv3 : STree :=
  (N (N (N L (-1, 0, 0, 0) 2 L) (-1, 1, 0, 0) 6 L) (0, 0, 0, 0) 10 (N (N L (1, -1, 0, 0) 6 L) (1, 0, 0, 0) 2
  L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 4: 5 states. -/
def lv4 : STree :=
  (N (N (N L (-1, 0, 0, 0) 6 L) (-1, 1, 0, 0) 14 L) (0, 0, 0, 0) 24 (N (N L (1, -1, 0, 0) 14 L) (1, 0, 0, 0)
  6 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 5: 5 states. -/
def lv5 : STree :=
  (N (N (N L (-1, 0, 0, 0) 14 L) (-1, 1, 0, 0) 36 L) (0, 0, 0, 0) 60 (N (N L (1, -1, 0, 0) 36 L) (1, 0, 0, 0)
  14 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 6: 5 states. -/
def lv6 : STree :=
  (N (N (N L (-1, 0, 0, 0) 36 L) (-1, 1, 0, 0) 88 L) (0, 0, 0, 0) 148 (N (N L (1, -1, 0, 0) 88 L)
  (1, 0, 0, 0) 36 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 7: 5 states. -/
def lv7 : STree :=
  (N (N (N L (-1, 0, 0, 0) 88 L) (-1, 1, 0, 0) 220 L) (0, 0, 0, 0) 368 (N (N L (1, -1, 0, 0) 220 L)
  (1, 0, 0, 0) 88 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 8: 5 states. -/
def lv8 : STree :=
  (N (N (N L (-1, 0, 0, 0) 220 L) (-1, 1, 0, 0) 544 L) (0, 0, 0, 0) 912 (N (N L (1, -1, 0, 0) 544 L)
  (1, 0, 0, 0) 220 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 9: 5 states. -/
def lv9 : STree :=
  (N (N (N L (-1, 0, 0, 0) 544 L) (-1, 1, 0, 0) 1352 L) (0, 0, 0, 0) 2264 (N (N L (1, -1, 0, 0) 1352 L)
  (1, 0, 0, 0) 544 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 10: 5 states. -/
def lv10 : STree :=
  (N (N (N L (-1, 0, 0, 0) 1352 L) (-1, 1, 0, 0) 3352 L) (0, 0, 0, 0) 5616 (N (N L (1, -1, 0, 0) 3352 L)
  (1, 0, 0, 0) 1352 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 11: 5 states. -/
def lv11 : STree :=
  (N (N (N L (-1, 0, 0, 0) 3352 L) (-1, 1, 0, 0) 8320 L) (0, 0, 0, 0) 13936 (N (N L (1, -1, 0, 0) 8320 L)
  (1, 0, 0, 0) 3352 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 12: 5 states. -/
def lv12 : STree :=
  (N (N (N L (-1, 0, 0, 0) 8320 L) (-1, 1, 0, 0) 20640 L) (0, 0, 0, 0) 34576 (N (N L (1, -1, 0, 0) 20640 L)
  (1, 0, 0, 0) 8320 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 13: 5 states. -/
def lv13 : STree :=
  (N (N (N L (-1, 0, 0, 0) 20640 L) (-1, 1, 0, 0) 51216 L) (0, 0, 0, 0) 85792 (N (N L (1, -1, 0, 0) 51216 L)
  (1, 0, 0, 0) 20640 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 14: 5 states. -/
def lv14 : STree :=
  (N (N (N L (-1, 0, 0, 0) 51216 L) (-1, 1, 0, 0) 127072 L) (0, 0, 0, 0) 212864 (N (N L (1, -1, 0, 0) 127072
  L) (1, 0, 0, 0) 51216 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 15: 5 states. -/
def lv15 : STree :=
  (N (N (N L (-1, 0, 0, 0) 127072 L) (-1, 1, 0, 0) 315296 L) (0, 0, 0, 0) 528160 (N (N L (1, -1, 0, 0) 315296
  L) (1, 0, 0, 0) 127072 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 16: 5 states. -/
def lv16 : STree :=
  (N (N (N L (-1, 0, 0, 0) 315296 L) (-1, 1, 0, 0) 782304 L) (0, 0, 0, 0) 1310464 (N (N L (1, -1, 0, 0)
  782304 L) (1, 0, 0, 0) 315296 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 17: 5 states. -/
def lv17 : STree :=
  (N (N (N L (-1, 0, 0, 0) 782304 L) (-1, 1, 0, 0) 1941056 L) (0, 0, 0, 0) 3251520 (N (N L (1, -1, 0, 0)
  1941056 L) (1, 0, 0, 0) 782304 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 18: 5 states. -/
def lv18 : STree :=
  (N (N (N L (-1, 0, 0, 0) 1941056 L) (-1, 1, 0, 0) 4816128 L) (0, 0, 0, 0) 8067648 (N (N L (1, -1, 0, 0)
  4816128 L) (1, 0, 0, 0) 1941056 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 19: 5 states. -/
def lv19 : STree :=
  (N (N (N L (-1, 0, 0, 0) 4816128 L) (-1, 1, 0, 0) 11949760 L) (0, 0, 0, 0) 20017408 (N (N L (1, -1, 0, 0)
  11949760 L) (1, 0, 0, 0) 4816128 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 20: 5 states. -/
def lv20 : STree :=
  (N (N (N L (-1, 0, 0, 0) 11949760 L) (-1, 1, 0, 0) 29649664 L) (0, 0, 0, 0) 49667072 (N (N L (1, -1, 0, 0)
  29649664 L) (1, 0, 0, 0) 11949760 L))

end Data

/-! ### The levels, one kernel evaluation each -/

theorem lb0 : ∀ s : St, lv0.wt s ≤ walksA (step2 c) 0 s :=
  lvl0_bound (step2 c) lv0 (by decide +kernel)
theorem lb1 : ∀ s : St, lv1.wt s ≤ walksA (step2 c) 1 s :=
  lvlStep_bound (step2 c) lv0 lv1 0 lb0 (by decide +kernel)
theorem lb2 : ∀ s : St, lv2.wt s ≤ walksA (step2 c) 2 s :=
  lvlStep_bound (step2 c) lv1 lv2 1 lb1 (by decide +kernel)
theorem lb3 : ∀ s : St, lv3.wt s ≤ walksA (step2 c) 3 s :=
  lvlStep_bound (step2 c) lv2 lv3 2 lb2 (by decide +kernel)
theorem lb4 : ∀ s : St, lv4.wt s ≤ walksA (step2 c) 4 s :=
  lvlStep_bound (step2 c) lv3 lv4 3 lb3 (by decide +kernel)
theorem lb5 : ∀ s : St, lv5.wt s ≤ walksA (step2 c) 5 s :=
  lvlStep_bound (step2 c) lv4 lv5 4 lb4 (by decide +kernel)
theorem lb6 : ∀ s : St, lv6.wt s ≤ walksA (step2 c) 6 s :=
  lvlStep_bound (step2 c) lv5 lv6 5 lb5 (by decide +kernel)
theorem lb7 : ∀ s : St, lv7.wt s ≤ walksA (step2 c) 7 s :=
  lvlStep_bound (step2 c) lv6 lv7 6 lb6 (by decide +kernel)
theorem lb8 : ∀ s : St, lv8.wt s ≤ walksA (step2 c) 8 s :=
  lvlStep_bound (step2 c) lv7 lv8 7 lb7 (by decide +kernel)
theorem lb9 : ∀ s : St, lv9.wt s ≤ walksA (step2 c) 9 s :=
  lvlStep_bound (step2 c) lv8 lv9 8 lb8 (by decide +kernel)
theorem lb10 : ∀ s : St, lv10.wt s ≤ walksA (step2 c) 10 s :=
  lvlStep_bound (step2 c) lv9 lv10 9 lb9 (by decide +kernel)
theorem lb11 : ∀ s : St, lv11.wt s ≤ walksA (step2 c) 11 s :=
  lvlStep_bound (step2 c) lv10 lv11 10 lb10 (by decide +kernel)
theorem lb12 : ∀ s : St, lv12.wt s ≤ walksA (step2 c) 12 s :=
  lvlStep_bound (step2 c) lv11 lv12 11 lb11 (by decide +kernel)
theorem lb13 : ∀ s : St, lv13.wt s ≤ walksA (step2 c) 13 s :=
  lvlStep_bound (step2 c) lv12 lv13 12 lb12 (by decide +kernel)
theorem lb14 : ∀ s : St, lv14.wt s ≤ walksA (step2 c) 14 s :=
  lvlStep_bound (step2 c) lv13 lv14 13 lb13 (by decide +kernel)
theorem lb15 : ∀ s : St, lv15.wt s ≤ walksA (step2 c) 15 s :=
  lvlStep_bound (step2 c) lv14 lv15 14 lb14 (by decide +kernel)
theorem lb16 : ∀ s : St, lv16.wt s ≤ walksA (step2 c) 16 s :=
  lvlStep_bound (step2 c) lv15 lv16 15 lb15 (by decide +kernel)
theorem lb17 : ∀ s : St, lv17.wt s ≤ walksA (step2 c) 17 s :=
  lvlStep_bound (step2 c) lv16 lv17 16 lb16 (by decide +kernel)
theorem lb18 : ∀ s : St, lv18.wt s ≤ walksA (step2 c) 18 s :=
  lvlStep_bound (step2 c) lv17 lv18 17 lb17 (by decide +kernel)
theorem lb19 : ∀ s : St, lv19.wt s ≤ walksA (step2 c) 19 s :=
  lvlStep_bound (step2 c) lv18 lv19 18 lb18 (by decide +kernel)
theorem lb20 : ∀ s : St, lv20.wt s ≤ walksA (step2 c) 20 s :=
  lvlStep_bound (step2 c) lv19 lv20 19 lb19 (by decide +kernel)

/-- `G/H = gBase/hBase`: the least ratio `lv20(s)/u(s)` over the listed states, rounded down. -/
def gBase : ℕ := 4966706746832854560879746740
def hBase : ℕ := 100000000000000000000000000000000000000000000000000

/-- The base certificate, one kernel evaluation: `gBase·u(s) ≤ hBase·lv20(s)` and
`thNum·u(s) ≤ thDen·(2u(s₀) + u(s₁) + u(s₋₁))` at every listed state. -/
theorem base_ok : levelBaseOKT (step2 c) ut lv20 thNum thDen gBase hBase = true := by decide +kernel

/-- THE LOWER BOUND with the level base: `θⁿ·G·u(0) ≤ H·Z_(20+n)(f)` for every `n`, written in `ℕ`. -/
theorem Zn_lower_sharp (n : ℕ) :
    thNum ^ n * (gBase * ut.wt 0) ≤ thDen ^ n * (hBase * ZnOf (X ^ 2 - X - 1 : ℤ[X]) (20 + n)) := by
  rw [f_eq]
  exact ZnOf_quadratic_lower_level c ut lv20 thNum thDen gBase hBase 20 lb20 base_ok n

/-- The number of steps after level 20; the explicit `n` is `20 + nSharp = 125`. -/
def nSharp : ℕ := 105

/-- The power inequality at `N = 105`, by the kernel. -/
theorem hN_sharp : (4 * betaDen) ^ (20 + nSharp) * (thDen ^ nSharp * hBase)
    < thNum ^ nSharp * (gBase * ut.wt 0) * betaNum ^ (20 + nSharp) := by decide +kernel

/-- Control: at `N = 104` the same inequality FAILS. -/
theorem hN_sharp_fails_below : ¬ (4 * betaDen) ^ (20 + 104) * (thDen ^ 104 * hBase)
    < thNum ^ 104 * (gBase * ut.wt 0) * betaNum ^ (20 + 104) := by decide +kernel

theorem n1_eq : 20 + nSharp = 125 := by decide +kernel

/-- THE ROW at a sharper explicit `n`: for every positive root `β` of `f = X ^ 2 - X - 1` in a linearly ordered
field, `(4/β)^n < Zₙ(f)` at `n = 125`. -/
theorem fires_at_sharp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) :
    (4 / β) ^ 125 < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) 125 : ℕ) : K) := by
  have h := ZnOf_fires_at (X ^ 2 - X - 1 : ℤ[X]) thNum thDen hBase (gBase * ut.wt 0) 20 betaNum betaDen nSharp
    Zn_lower_sharp consts_pos.2.1 hN_sharp β hβ (root_ge_cast β hβ hroot)
  rwa [n1_eq] at h

/-- The graph layer against the builder: for `n = 1, …, 12`, `Zₙ(f)` is at least the builder's value
(`lv n` at the state `0`; the listed walks are genuine coincidences).  Lower bounds only. -/
theorem Zn_ge_builder : 2 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 1
    ∧ 4 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 2
    ∧ 10 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 3
    ∧ 24 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 4
    ∧ 60 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 5
    ∧ 148 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 6
    ∧ 368 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 7
    ∧ 912 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 8
    ∧ 2264 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 9
    ∧ 5616 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 10
    ∧ 13936 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 11
    ∧ 34576 ≤ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 12 := by
  rw [f_eq]
  exact
  ⟨le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv1 1 lb1),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv2 2 lb2),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv3 3 lb3),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv4 4 lb4),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv5 5 lb5),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv6 6 lb6),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv7 7 lb7),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv8 8 lb8),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv9 9 lb9),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv10 10 lb10),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv11 11 lb11),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quadratic_ge_of_level c lv12 12 lb12)⟩

/-- Control: with `gBase` raised by one unit the base certificate is REJECTED. -/
theorem base_fails_above :
    levelBaseOKT (step2 c) ut lv20 thNum thDen (gBase + 1) hBase = false := by decide +kernel

/-- Sizes: level 20 holds all 5 states; level 0 holds one. -/
theorem level_sizes : lv20.size = 5 ∧ lv0.size = 1 := by decide +kernel

end CoincidenceCount.Pisot1
