module
public import CoincidenceCount.Gen.Fires
public import CoincidenceCount.Gen.SmallDeg

@[expose] public section
/-!
# CoincidenceCount.Rows.Pisot1

Generated (row 1) by a script from the author's coincidence-graph builder (neither is in this repository) for the
general layer CoincidenceCount/Gen/Fires.lean, CoincidenceCount/Gen/SmallDeg.lean.  The script is not trusted: the kernel
re-checks everything (`fires_ok`, `hN`, the root lemmas, the counts).

f = X ^ 2 - X - 1   (degree 2; coefficient tuple c = (c₀, …) = (-1, -1)).   THE TEST FIRES.
Builder: raw 7 states, trimmed 5, 9 edges.  Here: the 5 trimmed states with a weight `u` (a RIGHT
vector: `θ·u(s) ≤ 2u(s₀) + u(s₁) + u(s₋₁)`, successors outside the list counting 0) and with their depth
to `0` (largest depth 2).  States are written with four coordinates; the unused ones are 0.
No trap, no archimedean test: the lower direction needs neither.
-/

open Polynomial

namespace CoincidenceCount.Pisot1

/-- The coefficients of `f` below the leading one, constant term first. -/
def c : ℤ × ℤ := (-1, -1)

theorem f_eq : (X ^ 2 - X - 1 : ℤ[X]) = quadratic c := by
  show (X ^ 2 - X - 1 : ℤ[X]) = X ^ 2 + C (-1 : ℤ) * X + C (-1 : ℤ)
  simp only [map_neg, map_one]
  ring

/-- `θ = thNum/thDen ≈ 2.4811943040`: the lower constant of the weight vector, rounded down. -/
def thNum : ℕ := 24811943040
def thDen : ℕ := 10000000000

/-- The largest weight (it is the weight of the state `0`). -/
def uMax : ℕ := 1000000000000000000000000000000

/-- The largest depth to `0`. -/
def depthMax : ℕ := 2

/-- `betaNum/betaDen ≈ 1.6180339887`: a rational lower bound of the positive root `β`. -/
def betaNum : ℕ := 16180339887
def betaDen : ℕ := 10000000000

/-- The number of steps after the delay `depthMax`; the explicit `n` is `depthMax + nSteps = 497`. -/
def nSteps : ℕ := 495

section Data
local notation "L" => STree.leaf
local notation "N" => STree.node

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The 5 trimmed states (the builder's), as a search tree, each with its weight `u` (the exact integer
power iterate `A^100 𝟙`, rounded down to scale 10^30). -/
def ut : STree :=
  (N (N (N L (-1, 0, 0, 0) 240597152046007811316768620608 L) (-1, 1, 0, 0) 596968283237315224128042278466 L)
  (0, 0, 0, 0) 1000000000000000000000000000000 (N (N L (1, -1, 0, 0) 596968283237315224128042278466 L)
  (1, 0, 0, 0) 240597152046007811316768620608 L))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The same states, each with its depth to `0` (the least number of steps `h ↦ X·h + d` leading to `0`
inside the list). -/
def dt : STree :=
  (N (N (N L (-1, 0, 0, 0) 2 L) (-1, 1, 0, 0) 1 L) (0, 0, 0, 0) 0 (N (N L (1, -1, 0, 0) 1 L) (1, 0, 0, 0) 2
  L))

end Data

/-- The lower certificate, ONE kernel evaluation (`firesOKT`, CoincidenceCount/Gen/Fires.lean): the depth tree is
correct (every state is `0` or has a successor one level down), no depth exceeds `depthMax`, every
weighted state has a depth and a weight `≤ uMax`, and
`thNum·u(s) ≤ thDen·(2u(s₀) + u(s₁) + u(s₋₁))` at every listed state. -/
theorem fires_ok : firesOKT (step2 c) ut dt thNum thDen uMax depthMax = true := by decide +kernel

theorem u0_eq : ut.wt 0 = uMax := by decide +kernel

theorem consts_pos : 0 < uMax ∧ 0 < betaNum ∧ 0 < thDen := by decide +kernel

/-- THE LOWER BOUND, finite form: `θⁿ·u(0) ≤ uMax·Z_(D+n)(f)` for every `n`, written in `ℕ`. -/
theorem Zn_lower (n : ℕ) :
    thNum ^ n * ut.wt 0 ≤ thDen ^ n * (uMax * ZnOf (X ^ 2 - X - 1 : ℤ[X]) (depthMax + n)) := by
  rw [f_eq]
  exact ZnOf_quadratic_lower c ut dt thNum thDen uMax depthMax fires_ok n

/-- The same with the weights cancelled (`u(0) = uMax`): `θⁿ ≤ Z_(2+n)(f)`, in `ℕ`. -/
theorem theta_pow_le (n : ℕ) : thNum ^ n ≤ thDen ^ n * ZnOf (X ^ 2 - X - 1 : ℤ[X]) (depthMax + n) := by
  have h := Zn_lower n
  rw [u0_eq] at h
  have h' : thNum ^ n * uMax ≤ (thDen ^ n * ZnOf (X ^ 2 - X - 1 : ℤ[X]) (depthMax + n)) * uMax :=
    le_of_le_of_eq h (by ring)
  exact Nat.le_of_mul_le_mul_right h' consts_pos.1

/-! ### Which root: the positive root is unique, and bracketed, in ANY linearly ordered field -/

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `(y − x)·S(x, y) = x^2·f(y) − y^2·f(x)`, with `S` a sum of monomials with coefficient `+1`
(`f = X^2 − g`, `g` with coefficients in `{0, 1}`: one sign change). -/
theorem key_id (x y : K) :
    (y - x) * (y + x + x * y) = x ^ 2 * (y ^ 2 - y - 1) - y ^ 2 * (x ^ 2 - x - 1) := by
  ring

/-- Two positive roots of `f` are equal. -/
theorem pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 2 - x - 1 = 0) (fy : y ^ 2 - y - 1 = 0) : x = y := by
  have hS : 0 < y + x + x * y := by positivity
  have key : (y - x) * (y + x + x * y) = 0 := by
    linear_combination x ^ 2 * fy - y ^ 2 * fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

/-- Every positive root is at least `16180339887/10000000000` (`f` is negative there). -/
theorem root_ge (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) : (16180339887 : K) ≤ 10000000000 * β := by
  by_contra hcon
  have hlt : (10000000000 : K) * β < 16180339887 := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 16180339887 / 10000000000 := ⟨_, rfl⟩
  have hpβ : β < p := by
    rw [hp, lt_div_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := lt_trans hβ hpβ
  have hS : 0 < p + β + β * p := by positivity
  have hF : p ^ 2 - p - 1 < 0 := by
    rw [hp]
    norm_num
  have key : (p - β) * (p + β + β * p) = β ^ 2 * (p ^ 2 - p - 1) := by
    linear_combination (-(p ^ 2)) * hroot
  have h1 : 0 < (p - β) * (p + β + β * p) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : β ^ 2 * (p ^ 2 - p - 1) < 0 := mul_neg_of_pos_of_neg (pow_pos hβ 2) hF
  linarith

/-- Every positive root is at most `16180339888/10000000000` (`f` is positive there). -/
theorem root_le (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) : 10000000000 * β ≤ (16180339888 : K) := by
  by_contra hcon
  have hlt : (16180339888 : K) < 10000000000 * β := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 16180339888 / 10000000000 := ⟨_, rfl⟩
  have hpβ : p < β := by
    rw [hp, div_lt_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := by
    rw [hp]
    norm_num
  have hS : 0 < β + p + p * β := by positivity
  have hF : 0 < p ^ 2 - p - 1 := by
    rw [hp]
    norm_num
  have key : (β - p) * (β + p + p * β) = -(β ^ 2 * (p ^ 2 - p - 1)) := by
    linear_combination (p ^ 2) * hroot
  have h1 : 0 < (β - p) * (β + p + p * β) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : 0 < β ^ 2 * (p ^ 2 - p - 1) := mul_pos (pow_pos hβ 2) hF
  linarith

/-- The bracket of the positive root, in any linearly ordered field (no completeness used). -/
theorem pos_root_bracket (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) :
    (16180339887 : K) ≤ 10000000000 * β ∧ 10000000000 * β ≤ (16180339888 : K) :=
  ⟨root_ge β hβ hroot, root_le β hβ hroot⟩

theorem root_ge_cast (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) :
    ((betaNum : ℕ) : K) ≤ ((betaDen : ℕ) : K) * β := by
  show ((16180339887 : ℕ) : K) ≤ ((10000000000 : ℕ) : K) * β
  push_cast
  exact root_ge β hβ hroot

end

/-! ### The row -/

/-- The one inequality between explicit naturals, by the kernel: with `θ = thNum/thDen`, `P/Qd = betaNum/betaDen`,
`(4·Qd)^(D+N)·(thDen^N·uMax) < thNum^N·u(0)·P^(D+N)`, i.e. `(4·Qd/P)^(D+N) < θ^N·u(0)/uMax`, at `N = 495`. -/
theorem hN : (4 * betaDen) ^ (depthMax + nSteps) * (thDen ^ nSteps * uMax)
    < thNum ^ nSteps * ut.wt 0 * betaNum ^ (depthMax + nSteps) := by decide +kernel

theorem n0_eq : depthMax + nSteps = 497 := by decide +kernel

/-- THE ROW, at an explicit `n`.  For every positive root `β` of `f = X ^ 2 - X - 1` in a linearly ordered field,
`(4/β)^n < Zₙ(f)` at `n = 497`.  `N = 495` is the least `N` for which the inequality `hN` holds with these constants (Python); it is NOT claimed to be the least `n` at which the test fires. -/
theorem fires_at {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) :
    (4 / β) ^ 497 < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) 497 : ℕ) : K) := by
  have h := ZnOf_fires_at (X ^ 2 - X - 1 : ℤ[X]) thNum thDen uMax (ut.wt 0) depthMax betaNum betaDen nSteps
    Zn_lower consts_pos.2.1 hN β hβ (root_ge_cast β hβ hroot)
  rwa [n0_eq] at h

/-- THE ROW.  For every positive root `β` of `f = X ^ 2 - X - 1` in a linearly ordered field, THE TEST FIRES:
there is `n ≥ 1` with `(4/β)ⁿ < Zₙ(f)`. -/
theorem fires {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : K) :=
  ⟨497, by norm_num, fires_at β hβ hroot⟩

/-- The same with `ZnOf` written out: the statement does not depend on where the definition lives. -/
theorem fires_unfolded {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n
      < ((Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
          (X ^ 2 - X - 1 : ℤ[X]) ∣
            ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} : ℕ) : K) :=
  fires β hβ hroot

/-! ### The hypotheses are not empty -/

/-- A positive real root exists, in the stated bracket (intermediate value theorem). -/
theorem exists_pos_root : ∃ β : ℝ, (16180339887 : ℝ) ≤ 10000000000 * β ∧ 10000000000 * β ≤ 16180339888
    ∧ β ^ 2 - β - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 2 - x - 1)
      (Set.Icc (16180339887 / 10000000000) (16180339888 / 10000000000)) := by fun_prop
  have h := intermediate_value_Icc
    (show (16180339887 / 10000000000 : ℝ) ≤ 16180339888 / 10000000000 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc
      ((fun x : ℝ => x ^ 2 - x - 1) (16180339887 / 10000000000))
      ((fun x : ℝ => x ^ 2 - x - 1) (16180339888 / 10000000000)) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨s, hs, hs0⟩ := h hmem
  have hl := hs.1
  have hh := hs.2
  exact ⟨s, by linarith, by linarith, hs0⟩

theorem fires_real_instance : ∃ β : ℝ, 0 < β ∧ β ^ 2 - β - 1 = 0 ∧
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) n : ℕ) : ℝ) := by
  obtain ⟨β, h1, -, h3⟩ := exists_pos_root
  have hβ : (0 : ℝ) < β := by linarith
  exact ⟨β, hβ, h3, fires β hβ h3⟩

/-! ### The definition check: the first values of `Zₙ(f)` from the definition alone -/

/-- The 64 pairs of words of length 3, counted by the kernel. -/
theorem count_three :
    Fintype.card {w : (Fin 3 → Fin 2) × (Fin 3 → Fin 2) // ∀ j : Fin 2, rho3Q c w j = 0} = 10 := by
  decide +kernel

/-- From the definition alone (no graph, no certificate): `Zₙ = 2ⁿ` for `n ≤ 2` (true for every monic
polynomial of degree 2) and `Z_3 = 10` (the first value that depends on the coefficients). -/
theorem Zn_small : ZnOf (X ^ 2 - X - 1 : ℤ[X]) 1 = 2 ∧ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 2 = 4
    ∧ ZnOf (X ^ 2 - X - 1 : ℤ[X]) 3 = 10 := by
  rw [f_eq]
  refine ⟨ZnOf_quadratic_of_le_two c 1 (by norm_num), ZnOf_quadratic_of_le_two c 2 (by norm_num), ?_⟩
  rw [ZnOf_quadratic_three]
  exact count_three

/-! ### Controls -/

/-- Control: the conclusion is not automatic.  At `n = 1` the test does NOT fire: `Z₁ = 2 ≤ 4/β`. -/
theorem not_at_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 2 - β - 1 = 0) :
    ¬ (4 / β) ^ 1 < ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) 1 : ℕ) : K) := by
  have h1 : ((ZnOf (X ^ 2 - X - 1 : ℤ[X]) 1 : ℕ) : K) = 2 := by
    rw [Zn_small.1]
    norm_num
  have h2 := root_le β hβ hroot
  rw [pow_one, h1, not_lt, le_div_iff₀ hβ]
  linarith

/-- Sizes: 5 states in each tree, and 9 (state, digit) pairs whose successor is again a listed state
(the builder's edge count). -/
theorem sizes : ut.size = 5 ∧ dt.size = 5
    ∧ (ut.keys.map fun s =>
        (([0, 1, -1] : List ℤ).filter fun d => ut.has (step2 c s d)).length).sum = 9 := by
  decide +kernel

/-- Control: with `thNum` raised by one unit (to `24811943041`) the certificate is REJECTED, so the weight
inequality is really checked and `θ` cannot be raised at this vector. -/
theorem cert_fails_above : firesOKT (step2 c) ut dt 24811943041 thDen uMax depthMax = false := by
  decide +kernel

/-- Control: without the depth tree the certificate is REJECTED (reachability is really used). -/
theorem cert_fails_without_depth :
    firesOKT (step2 c) ut STree.leaf thNum thDen uMax depthMax = false := by decide +kernel

end CoincidenceCount.Pisot1
