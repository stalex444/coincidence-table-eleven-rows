module
public import CoincidenceCount.Gen.Levels
public import CoincidenceCount.Rows.Pisot3

@[expose] public section
/-!
# CoincidenceCount.Rows.Pisot3Sharp

Generated (row 3) by a script that is not in this repository.  A SHARPER EXPLICIT `n` for f = X ^ 4 - X ^ 3 - X ^ 2 - X - 1, through level trees
(CoincidenceCount/Gen/Levels.lean), with the weight vector `ut`, `θ = thNum/thDen` and the bracket of `β` of
CoincidenceCount/Rows/Pisot3.lean, unchanged.  The script is not trusted: the kernel re-checks every level
(`lb0` … `lb12`), the base inequality (`base_ok`) and the power inequality (`hN_sharp`).

Level `k` (`lv k`) holds, for each trimmed state `s`, the number of weighted walks of length `k` from `s` to `0`
inside the trimmed graph (states with value 0 omitted): 13 levels, 97 nodes in all.  Each level is
checked against the one below by its own small theorem.  Then `G·u(s) ≤ H·lv12(s)` at every state gives
`θⁿ·G·u(0) ≤ H·Z_(12+n)(f)`, and the test fires at `n = 12 + 1 = 13`.
`fires_at_sharp` is an upper bound of the least `n`; that it is the least is NOT proved.
-/

open Polynomial

namespace CoincidenceCount.Pisot3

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
  (N (N L (-1, -1, -1, 1) 1 L) (0, 0, 0, 0) 2 (N L (1, 1, 1, -1) 1 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 2: 5 states. -/
def lv2 : STree :=
  (N (N (N L (-1, -1, -1, 1) 2 L) (-1, -1, 1, 0) 1 L) (0, 0, 0, 0) 4 (N (N L (1, 1, -1, 0) 1 L) (1, 1, 1, -1)
  2 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 3: 7 states. -/
def lv3 : STree :=
  (N (N (N L (-1, -1, -1, 1) 4 L) (-1, -1, 1, 0) 2 (N L (-1, 1, 0, 0) 1 L)) (0, 0, 0, 0) 8 (N (N L
  (1, -1, 0, 0) 1 L) (1, 1, -1, 0) 2 (N L (1, 1, 1, -1) 4 L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 4: 9 states. -/
def lv4 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 8 L) (-1, -1, 1, 0) 4 L) (-1, 0, 0, 0) 1 (N L (-1, 1, 0, 0) 2 L))
  (0, 0, 0, 0) 16 (N (N (N L (1, -1, 0, 0) 2 L) (1, 0, 0, 0) 1 L) (1, 1, -1, 0) 4 (N L (1, 1, 1, -1) 8 L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 5: 9 states. -/
def lv5 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 18 L) (-1, -1, 1, 0) 8 L) (-1, 0, 0, 0) 2 (N L (-1, 1, 0, 0) 4 L))
  (0, 0, 0, 0) 34 (N (N (N L (1, -1, 0, 0) 4 L) (1, 0, 0, 0) 2 L) (1, 1, -1, 0) 8 (N L (1, 1, 1, -1) 18 L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 6: 9 states. -/
def lv6 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 38 L) (-1, -1, 1, 0) 18 L) (-1, 0, 0, 0) 4 (N L (-1, 1, 0, 0) 8 L))
  (0, 0, 0, 0) 72 (N (N (N L (1, -1, 0, 0) 8 L) (1, 0, 0, 0) 4 L) (1, 1, -1, 0) 18 (N L (1, 1, 1, -1) 38 L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 7: 9 states. -/
def lv7 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 80 L) (-1, -1, 1, 0) 38 L) (-1, 0, 0, 0) 8 (N L (-1, 1, 0, 0) 18 L))
  (0, 0, 0, 0) 152 (N (N (N L (1, -1, 0, 0) 18 L) (1, 0, 0, 0) 8 L) (1, 1, -1, 0) 38 (N L (1, 1, 1, -1) 80
  L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 8: 9 states. -/
def lv8 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 168 L) (-1, -1, 1, 0) 80 L) (-1, 0, 0, 0) 18 (N L (-1, 1, 0, 0) 38 L))
  (0, 0, 0, 0) 320 (N (N (N L (1, -1, 0, 0) 38 L) (1, 0, 0, 0) 18 L) (1, 1, -1, 0) 80 (N L (1, 1, 1, -1) 168
  L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 9: 9 states. -/
def lv9 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 356 L) (-1, -1, 1, 0) 168 L) (-1, 0, 0, 0) 38 (N L (-1, 1, 0, 0) 80 L))
  (0, 0, 0, 0) 676 (N (N (N L (1, -1, 0, 0) 80 L) (1, 0, 0, 0) 38 L) (1, 1, -1, 0) 168 (N L (1, 1, 1, -1) 356
  L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 10: 9 states. -/
def lv10 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 752 L) (-1, -1, 1, 0) 356 L) (-1, 0, 0, 0) 80 (N L (-1, 1, 0, 0) 168 L))
  (0, 0, 0, 0) 1428 (N (N (N L (1, -1, 0, 0) 168 L) (1, 0, 0, 0) 80 L) (1, 1, -1, 0) 356 (N L (1, 1, 1, -1)
  752 L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 11: 9 states. -/
def lv11 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 1588 L) (-1, -1, 1, 0) 752 L) (-1, 0, 0, 0) 168 (N L (-1, 1, 0, 0) 356 L))
  (0, 0, 0, 0) 3016 (N (N (N L (1, -1, 0, 0) 356 L) (1, 0, 0, 0) 168 L) (1, 1, -1, 0) 752 (N L (1, 1, 1, -1)
  1588 L)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Level 12: 9 states. -/
def lv12 : STree :=
  (N (N (N (N L (-1, -1, -1, 1) 3352 L) (-1, -1, 1, 0) 1588 L) (-1, 0, 0, 0) 356 (N L (-1, 1, 0, 0) 752 L))
  (0, 0, 0, 0) 6368 (N (N (N L (1, -1, 0, 0) 752 L) (1, 0, 0, 0) 356 L) (1, 1, -1, 0) 1588 (N L (1, 1, 1, -1)
  3352 L)))

end Data

/-! ### The levels, one kernel evaluation each -/

theorem lb0 : ∀ s : St, lv0.wt s ≤ walksA (stepG c) 0 s :=
  lvl0_bound (stepG c) lv0 (by decide +kernel)
theorem lb1 : ∀ s : St, lv1.wt s ≤ walksA (stepG c) 1 s :=
  lvlStep_bound (stepG c) lv0 lv1 0 lb0 (by decide +kernel)
theorem lb2 : ∀ s : St, lv2.wt s ≤ walksA (stepG c) 2 s :=
  lvlStep_bound (stepG c) lv1 lv2 1 lb1 (by decide +kernel)
theorem lb3 : ∀ s : St, lv3.wt s ≤ walksA (stepG c) 3 s :=
  lvlStep_bound (stepG c) lv2 lv3 2 lb2 (by decide +kernel)
theorem lb4 : ∀ s : St, lv4.wt s ≤ walksA (stepG c) 4 s :=
  lvlStep_bound (stepG c) lv3 lv4 3 lb3 (by decide +kernel)
theorem lb5 : ∀ s : St, lv5.wt s ≤ walksA (stepG c) 5 s :=
  lvlStep_bound (stepG c) lv4 lv5 4 lb4 (by decide +kernel)
theorem lb6 : ∀ s : St, lv6.wt s ≤ walksA (stepG c) 6 s :=
  lvlStep_bound (stepG c) lv5 lv6 5 lb5 (by decide +kernel)
theorem lb7 : ∀ s : St, lv7.wt s ≤ walksA (stepG c) 7 s :=
  lvlStep_bound (stepG c) lv6 lv7 6 lb6 (by decide +kernel)
theorem lb8 : ∀ s : St, lv8.wt s ≤ walksA (stepG c) 8 s :=
  lvlStep_bound (stepG c) lv7 lv8 7 lb7 (by decide +kernel)
theorem lb9 : ∀ s : St, lv9.wt s ≤ walksA (stepG c) 9 s :=
  lvlStep_bound (stepG c) lv8 lv9 8 lb8 (by decide +kernel)
theorem lb10 : ∀ s : St, lv10.wt s ≤ walksA (stepG c) 10 s :=
  lvlStep_bound (stepG c) lv9 lv10 9 lb9 (by decide +kernel)
theorem lb11 : ∀ s : St, lv11.wt s ≤ walksA (stepG c) 11 s :=
  lvlStep_bound (stepG c) lv10 lv11 10 lb10 (by decide +kernel)
theorem lb12 : ∀ s : St, lv12.wt s ≤ walksA (stepG c) 12 s :=
  lvlStep_bound (stepG c) lv11 lv12 11 lb11 (by decide +kernel)

/-- `G/H = gBase/hBase`: the least ratio `lv12(s)/u(s)` over the listed states, rounded down. -/
def gBase : ℕ := 636692840616591479750243
def hBase : ℕ := 100000000000000000000000000000000000000000000000000

/-- The base certificate, one kernel evaluation: `gBase·u(s) ≤ hBase·lv12(s)` and
`thNum·u(s) ≤ thDen·(2u(s₀) + u(s₁) + u(s₋₁))` at every listed state. -/
theorem base_ok : levelBaseOKT (stepG c) ut lv12 thNum thDen gBase hBase = true := by decide +kernel

/-- THE LOWER BOUND with the level base: `θⁿ·G·u(0) ≤ H·Z_(12+n)(f)` for every `n`, written in `ℕ`. -/
theorem Zn_lower_sharp (n : ℕ) :
    thNum ^ n * (gBase * ut.wt 0) ≤ thDen ^ n * (hBase * ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) (12 + n)) := by
  rw [f_eq]
  exact ZnOf_quartic_lower_level c ut lv12 thNum thDen gBase hBase 12 lb12 base_ok n

/-- The number of steps after level 12; the explicit `n` is `12 + nSharp = 13`. -/
def nSharp : ℕ := 1

/-- The power inequality at `N = 1`, by the kernel. -/
theorem hN_sharp : (4 * betaDen) ^ (12 + nSharp) * (thDen ^ nSharp * hBase)
    < thNum ^ nSharp * (gBase * ut.wt 0) * betaNum ^ (12 + nSharp) := by decide +kernel

/-- Control: at `N = 0` the same inequality FAILS. -/
theorem hN_sharp_fails_below : ¬ (4 * betaDen) ^ (12 + 0) * (thDen ^ 0 * hBase)
    < thNum ^ 0 * (gBase * ut.wt 0) * betaNum ^ (12 + 0) := by decide +kernel

theorem n1_eq : 12 + nSharp = 13 := by decide +kernel

/-- THE ROW at a sharper explicit `n`: for every positive root `β` of `f = X ^ 4 - X ^ 3 - X ^ 2 - X - 1` in a linearly ordered
field, `(4/β)^n < Zₙ(f)` at `n = 13`. -/
theorem fires_at_sharp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β ^ 3 - β ^ 2 - β - 1 = 0) :
    (4 / β) ^ 13 < ((ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 13 : ℕ) : K) := by
  have h := ZnOf_fires_at (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) thNum thDen hBase (gBase * ut.wt 0) 12 betaNum betaDen nSharp
    Zn_lower_sharp consts_pos.2.1 hN_sharp β hβ (root_ge_cast β hβ hroot)
  rwa [n1_eq] at h

/-- The graph layer against the builder: for `n = 1, …, 12`, `Zₙ(f)` is at least the builder's value
(`lv n` at the state `0`; the listed walks are genuine coincidences).  Lower bounds only. -/
theorem Zn_ge_builder : 2 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 1
    ∧ 4 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 2
    ∧ 8 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 3
    ∧ 16 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 4
    ∧ 34 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 5
    ∧ 72 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 6
    ∧ 152 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 7
    ∧ 320 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 8
    ∧ 676 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 9
    ∧ 1428 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 10
    ∧ 3016 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 11
    ∧ 6368 ≤ ZnOf (X ^ 4 - X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) 12 := by
  rw [f_eq]
  exact
  ⟨le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv1 1 lb1),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv2 2 lb2),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv3 3 lb3),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv4 4 lb4),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv5 5 lb5),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv6 6 lb6),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv7 7 lb7),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv8 8 lb8),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv9 9 lb9),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv10 10 lb10),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv11 11 lb11),
   le_of_eq_of_le (by decide +kernel) (ZnOf_quartic_ge_of_level c lv12 12 lb12)⟩

/-- Control: with `gBase` raised by one unit the base certificate is REJECTED. -/
theorem base_fails_above :
    levelBaseOKT (stepG c) ut lv12 thNum thDen (gBase + 1) hBase = false := by decide +kernel

/-- Sizes: level 12 holds all 9 states; level 0 holds one. -/
theorem level_sizes : lv12.size = 9 ∧ lv0.size = 1 := by decide +kernel

end CoincidenceCount.Pisot3
